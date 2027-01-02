import Border26
import PanelProof26
namespace Border26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset EdgeWide26
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] price frame16

theorem item_eq {u : ℕ} {T : Book} (ht : ∀ x : Bool, (List.range 12).all (tab T x) = true)
    (hu : u < 12) (p : Places) (b : Fin 2) (s : Places) (z : Grid)
    (hz : z ∈ (frame16 0).active) (i : Fin 39) :
    let t := item p b T s z
    let P := rate 0 (lane i) p u 0 z
    let n := base (frame16 0) b u 0 s z
    t.1 * slot t.2.1 (39*u+i.val) = P n ∧
    t.1 * slot t.2.2 (39*u+i.val) = P (n+(u+1)) := by
  have hm : mass 0 z.1 z.2 = 154 := by
    simp only [Frame.active,cells,mem_filter] at hz
    rw [mass, if_pos hz.2]
    rfl
  obtain ⟨h₀,h₁⟩ := Panel26.code_eq b s z u 0
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp (ht (p.1 == z.1)) _
    (List.mem_range.mpr h₀)) u (List.mem_range.mpr hu)
  simp only [checkPair,Bool.and_eq_true,beq_iff_eq,h₁] at h₂
  obtain ⟨⟨⟨ha,hb⟩,hx⟩,hy⟩ := h₂
  have hk : topX (if p.1 = z.1 then 3 else 0) u ≤ 64 := by
    rcases u with _|_|u <;> simp only [topX] <;> omega
  dsimp only [item,rate,lane]
  rw [← Panel26.cut_lane _ _ _ i.isLt, ← Panel26.cut_lane _ _ _ i.isLt, hm]
  rw [hx,hy,(Local25.product_ok hk ha i.isLt).1,(Local25.product_ok hk hb i.isLt).1]
  unfold factor rowUnit mult
  constructor <;> rw [← Nat.mul_assoc,Nat.mul_comm (topY _ _)]

theorem point {p : Places} {b : Fin 2} {u D : ℕ} {T : Book}
    (ht : ∀ x : Bool, (List.range 12).all (tab T x) = true) (h : verify p b T D = true)
    (hu : u < 12) (i : Fin 39) (s : Places) :
    candidate (frame16 0) (rate 0 (lane i) p u 0) b u 0 s ≤
      slot D (39*u+i.val) := by
  have hi : 39*u+i.val < width := by unfold width;omega
  have hh := List.all_eq_true.mp h s (Local25.marks_full s)
  obtain ⟨hs,a,ha,hb⟩ := sound hh hi
  let P := rate 0 (lane i) p u 0
  let F := frame16 0
  let x := base F b u 0 s
  let f := item p b T s
  have hm (z : Grid) (hz : z ∈ Local25.cells25 0) : f z ∈ (Local25.cells25 0).map f :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have hz0 (z : Grid) (hz : z ∈ Local25.cells25 0) :
      slot (before (f z)) (39*u+i.val) = P z (x z) ∧
      slot (after (f z)) (39*u+i.val) = P z (x z + (u+1)*1) := by
    have he := item_eq ht hu p b s z
      (by have hj := List.mem_toFinset.mpr hz; rw [Local25.cells_set] at hj;exact hj) i
    have hr := small_slots (hs (f z) (hm z hz)) hi
    rw [Nat.mul_one]; exact ⟨hr.1.1.trans he.1,hr.2.1.trans he.2⟩
  have hv : value F P x ≤
      ((Local25.cells25 0).map (fun z => slot (before (f z)) (39*u+i.val))).sum := by
    unfold value
    change ∑ z ∈ (frame16 (0/560)).active, P z (x z) ≤ _
    rw [← Local25.cells_set]
    apply le_trans (Local25.listUpper _ _)
    exact (congrArg List.sum (List.map_congr_left fun z hz => (hz0 z hz).1.symm)).le
  have hg : gain F P x ((u+1)*1) ≤ a := by
    apply Finset.sup_le
    intro z hz
    have hz' : z ∈ Local25.cells25 0 := List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz)
    have hj := hb (f z) (hm z hz')
    rw [(hz0 z hz').1,(hz0 z hz').2] at hj
    exact hj
  rw [List.map_map] at ha
  exact le_trans (Nat.add_le_add hv hg) ha.le

theorem edge_ok {p : Places} {b : Fin 2} {D : ℕ} {T : Book}
    (ht : ∀ x : Bool, (List.range 12).all (tab T x) = true)
    (h : verify p b T D = true) (i : Fin 39) {u : ℕ} (hu : u < 12) :
    freeAt 0 (rate 0 (lane i) p) b u 0 ≤ up (slot D (39*u+i.val)) (denX u * denY 0) := by
  unfold freeAt up
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Finset.sup_le fun s _ =>
     point ht h hu i s) _) _
end
end Border26
#print axioms Border26.edge_ok
