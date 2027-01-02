import Panel26

namespace Panel26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset Wide26
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] price frame16

theorem code_eq (b : Fin 2) (s : Places) (z : Grid) (u v : ℕ) :
    code b s z < 12 ∧
    arg u (code b s z) v = base (frame16 0) b u v s z := by
  simp only [code,arg,base]
  split_ifs <;> simp <;> omega

theorem cut_lane (w l i : ℕ) (h : i < 39) :
    slot (slice w l) i = slot w (39*l+i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_slot,bit_slot,slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rw [show 4992*l+(128*i+j)=128*(39*l+i)+j by omega]
  by_cases hj : j < 128
  · simp only [decide_eq_true hj, decide_eq_true (show 128*i+j < 4992 by omega), Bool.true_and]
  · simp [hj]

theorem item_eq {u l : ℕ} {T : Book} (ht : tableCheck u T = true)
    (hl : l < 8) (p : Places) (b : Fin 2) (s : Places) (z : Grid)
    (hz : z ∈ (frame16 0).active) (i : Fin 39) :
    let t := item p.1 b u T s z
    let P := rate 0 (lane i) p u (l+1) z
    let n := base (frame16 0) b u (l+1) s z
    t.1 * slot t.2.1 (39*l+i.val) = P n ∧
    t.1 * slot t.2.2 (39*l+i.val) = P (n+(u+1)*(l+2)) := by
  have hm : mass 0 z.1 z.2 = 154 := by
    simp only [Frame.active,cells,mem_filter] at hz
    rw [mass, if_pos hz.2]
    rfl
  obtain ⟨h₀,h₁⟩ := code_eq b s z u (l+1)
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr h₀)) l
    (List.mem_range.mpr hl)
  simp only [Bool.and_eq_true,beq_iff_eq,h₁] at h₂
  dsimp only [item, rate, lane]
  rw [← cut_lane _ _ _ i.isLt, ← cut_lane _ _ _ i.isLt, h₂.1,h₂.2,hm]
  exact ⟨rfl,rfl⟩

theorem point {p : Places} {b : Fin 2} {u l D : ℕ} {T : Book}
    (ht : tableCheck u T = true) (h : panel p.1 b u T D = true)
    (hl : l < 8) (i : Fin 39) (s : Places) :
    candidate (frame16 0) (rate 0 (lane i) p u (l+1)) b u (l+1) s ≤
      slot D (39*l+i.val) := by
  have hi : 39*l+i.val < width := by unfold width;omega
  have hh := List.all_eq_true.mp h s (Local25.marks_full s)
  obtain ⟨hs,a,ha,hb⟩ := sound hh hi
  let P := rate 0 (lane i) p u (l+1)
  let F := frame16 0
  let x := base F b u (l+1) s
  let f := item p.1 b u T s
  have hm (z : Grid) (hz : z ∈ Local25.cells25 0) : f z ∈ (Local25.cells25 0).map f :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have hz0 (z : Grid) (hz : z ∈ Local25.cells25 0) :
      slot (before (f z)) (39*l+i.val) = P z (x z) ∧
      slot (after (f z)) (39*l+i.val) = P z (x z + (u+1)*(l+2)) := by
    have he := item_eq ht hl p b s z
      (by have hj := List.mem_toFinset.mpr hz; rw [Local25.cells_set] at hj;exact hj) i
    have hr := small_slots (hs (f z) (hm z hz)) hi
    exact ⟨hr.1.1.trans he.1,hr.2.1.trans he.2⟩
  have hv : value F P x ≤
      ((Local25.cells25 0).map (fun z => slot (before (f z)) (39*l+i.val))).sum := by
    unfold value
    change ∑ z ∈ (frame16 (0/560)).active, P z (x z) ≤ _
    rw [← Local25.cells_set]
    apply le_trans (Local25.listUpper _ _)
    exact (congrArg List.sum (List.map_congr_left fun z hz => (hz0 z hz).1.symm)).le
  have hg : gain F P x ((u+1)*(l+2)) ≤ a := by
    apply Finset.sup_le
    intro z hz
    have hz' : z ∈ Local25.cells25 0 := List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz)
    have hj := hb (f z) (hm z hz')
    rw [(hz0 z hz').1,(hz0 z hz').2] at hj
    exact hj
  rw [List.map_map] at ha
  exact le_trans (Nat.add_le_add hv hg) ha.le

def quota (u D i : ℕ) :=
  ∑ l ∈ range 8, up (slot D (39*l+i)) (denX u * denY (l+1))

theorem paid {p : Places} {b : Fin 2} {u D : ℕ} {T : Book}
    (ht : tableCheck u T = true) (h : panel p.1 b u T D = true) (i : Fin 39) :
    (∑ l ∈ range 8, freeAt 0 (rate 0 (lane i) p) b u (l+1)) ≤ quota u D i.val := by
  refine Finset.sum_le_sum fun l hl => ?_
  unfold freeAt up
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Finset.sup_le fun s _ =>
     point ht h (mem_range.mp hl) i s) _) _
end
end Panel26
#print axioms Panel26.paid
