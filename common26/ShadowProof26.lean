import ShadowDef26
namespace Masked26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset EdgeWide26
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] price frame16

theorem code_eq (g : ℕ) (b : Fin 2) (s : Places) (z : Grid) (u : ℕ) :
    code g b s z < 12 ∧
    Panel26.arg u (code g b s z) 0 = base (frame16 (g/560)) b u 0 s z := by
  simp only [code,Panel26.arg,base]
  split_ifs <;> simp

theorem item_eq {u : ℕ} {g : ℕ} {T : Book} (hv : valid g = true) (ht : weights.all (fun m => (List.range 12).all (tab T m)) = true)
    (hu : u < 12) (h0 : 0 < u) (p : Places) (b : Fin 2) (s : Places) (z : Grid)
    (hz : z ∈ (frame16 (g/560)).active) (i : Fin 39) :
    let t := item g p b T s z
    let P := rate g (lane i) p u 0 z
    let n := base (frame16 (g/560)) b u 0 s z
    t.1 * slot t.2.1 (39*u+i.val) = P n ∧
    t.1 * slot t.2.2 (39*u+i.val) = P (n+(u+1)) := by
  have hm : mass g z.1 z.2 ∈ weights := by
    have hn : z ∈ Local25.cells25 g := List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz)
    simpa using List.all_eq_true.mp hv z hn
  obtain ⟨h₀,h₁⟩ := code_eq g b s z u
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht _ hm) _
    (List.mem_range.mpr h₀)) u (List.mem_range.mpr hu)
  simp only [checkPair,Bool.and_eq_true,beq_iff_eq,h₁] at h₂
  obtain ⟨⟨⟨ha,hb⟩,hx⟩,hy⟩ := h₂
  have hk : topX 0 u ≤ 64 := by rcases u with _|_|u <;> simp only [topX] <;> omega
  have htop : topX (rowUnit p z) u = topX 0 u := by
    rcases u with _|_|u
    · omega
    · rfl
    · rfl
  dsimp only [item,rate,lane]
  rw [← Panel26.cut_lane _ _ _ i.isLt, ← Panel26.cut_lane _ _ _ i.isLt]
  rw [hx,hy,(Local25.product_ok hk ha i.isLt).1,(Local25.product_ok hk hb i.isLt).1]
  unfold factor mult
  rw [htop]
  constructor <;> rw [← Nat.mul_assoc,Nat.mul_comm (topY _ _)]

theorem point {p : Places} {b : Fin 2} {u D : ℕ} {g : ℕ} {T : Book} (hv : valid g = true)
    (ht : weights.all (fun m => (List.range 12).all (tab T m)) = true) (h : verify g p b T D = true)
    (hu : u < 12) (h0 : 0 < u) (i : Fin 39) (s : Places) :
    candidate (frame16 (g/560)) (rate g (lane i) p u 0) b u 0 s ≤
      slot D (39*u+i.val) := by
  have hi : 39*u+i.val < width := by unfold width;omega
  have hh := List.all_eq_true.mp h s (Local25.marks_full s)
  obtain ⟨hs,a,ha,hb⟩ := sound hh hi
  let P := rate g (lane i) p u 0
  let F := frame16 (g/560)
  let x := base F b u 0 s
  let f := item g p b T s
  have hm (z : Grid) (hz : z ∈ Local25.cells25 g) : f z ∈ (Local25.cells25 g).map f :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have hz0 (z : Grid) (hz : z ∈ Local25.cells25 g) :
      slot (before (f z)) (39*u+i.val) = P z (x z) ∧
      slot (after (f z)) (39*u+i.val) = P z (x z + (u+1)*1) := by
    have he := item_eq hv ht hu h0 p b s z
      (by have hj := List.mem_toFinset.mpr hz; rw [Local25.cells_set] at hj;exact hj) i
    have hr := small_slots (hs (f z) (hm z hz)) hi
    rw [Nat.mul_one]; exact ⟨hr.1.1.trans he.1,hr.2.1.trans he.2⟩
  have hv : value F P x ≤
      ((Local25.cells25 g).map (fun z => slot (before (f z)) (39*u+i.val))).sum := by
    unfold value
    change ∑ z ∈ (frame16 (g/560)).active, P z (x z) ≤ _
    rw [← Local25.cells_set]
    apply le_trans (Local25.listUpper _ _)
    exact (congrArg List.sum (List.map_congr_left fun z hz => (hz0 z hz).1.symm)).le
  have hg : gain F P x ((u+1)*1) ≤ a := by
    apply Finset.sup_le
    intro z hz
    have hz' : z ∈ Local25.cells25 g := List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz)
    have hj := hb (f z) (hm z hz')
    rw [(hz0 z hz').1,(hz0 z hz').2] at hj
    exact hj
  rw [List.map_map] at ha
  exact le_trans (Nat.add_le_add hv hg) ha.le

theorem edge_ok {p : Places} {b : Fin 2} {D : ℕ} {g : ℕ} {T : Book} (hv : valid g = true)
    (ht : weights.all (fun m => (List.range 12).all (tab T m)) = true)
    (h : verify g p b T D = true) (i : Fin 39) {u : ℕ} (hu : u < 12) (h0 : 0 < u) :
    freeAt g (rate g (lane i) p) b u 0 ≤ up (slot D (39*u+i.val)) (denX u * denY 0) := by
  unfold freeAt up
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Finset.sup_le fun s _ =>
     point hv ht h hu h0 i s) _) _
end
end Masked26
#print axioms Masked26.edge_ok
