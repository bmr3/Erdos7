import Reduced26
namespace Masked26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset EdgeWide26
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] price frame16

theorem onePoint {p : Places} {b : Fin 2} {u D : ℕ} {g : ℕ} {T : Book} (hv : valid g = true)
    (ht : weights.all (fun m => (List.range 12).all (tab T m)) = true) (s : Places)
    (hh : checkBill ((Local25.cells25 g).map (item g p b T s)) D = true)
    (hu : u < 12) (h0 : 0 < u) (i : Fin 39) :
    candidate (frame16 (g/560)) (rate g (lane i) p u 0) b u 0 s ≤
      slot D (39*u+i.val) := by
  have hi : 39*u+i.val < width := by unfold width;omega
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

end
end Masked26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset Masked26
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns OddCoverSum21.select
def rebated (a d u i D : ℕ) :=
  up (OddCoverBatch21.slot D (39*u+i) + u*(d*a)) (coarseDen u 0)
theorem rebate {g : ℕ} {P : Table} {q : Quad} {a D i u : ℕ}
    (hs : freeAt g P q.1 u 0 ≤ a)
    (hm : candidate (frame16 (g/560)) (P u 0) q.1 u 0 q.2 ≤
        OddCoverBatch21.slot D (39*u+i)) :
    commonAt g P q u 0 ≤ rebated a (denX u*denY 0) u i D := by
  let f := candidate (frame16 (g/560)) (P u 0) q.1 u 0
  let d := denX u * denY 0
  have hd : 0 < d := by
    unfold d
    rcases u with _|_|u
    · decide
    · decide
    · exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  change up (univ.sup f) d ≤ a at hs
  unfold up at hs
  rw [Nat.div_le_iff_le_mul hd,Nat.mul_comm a] at hs
  have ht : univ.sup f ≤ d * a := by omega
  have hr : (allowedPlaces q false true true).sup f ≤ d * a :=
    Finset.sup_le fun s _ => (Finset.le_sup (f:=f) (mem_univ s)).trans ht
  unfold commonAt rebated up
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  simp only [coarse,joinN,Nat.zero_mul,Nat.add_zero,project_all]
  exact Nat.add_le_add hm (Nat.mul_le_mul_left _ hr)

def subtotal1 (a : Entry) (x y D : ℕ) :=
  piece a.amounts x 12 +
  ((List.range 11).map fun v => let u := v+1
    rebated (piece a.amounts y u) (denX u*denY 0) u (plane a.tag) D).sum

theorem fromPoint {I : TableOfEntries} (hs : Splits I)
    {e a : Entry} {x y k j D : ℕ} {q : Quad} (ha : pick I k = some a)
    (hx : x < 140) (hy : y < 140) (h₁ : (decodeV16 x).1 = (decodeV16 e.key).1)
    (h₂ : (decodeV16 y).2 = (decodeV16 e.key).2)
    (hj : (decodeV16 j).2 = (decodeV16 e.key).2)
    (h₃ : agrees e a x y q.1.val = true)
    (hv : Masked26.valid e.g = true)
    (hh : EdgeWide26.checkBill ((Local25.cells25 e.g).map
      (Masked26.item e.g (decodeV16 j) q.1 BK q.2)) D = true) :
    secondPart e q ≤ subtotal1 a x y D := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h₃
  obtain ⟨⟨⟨⟨ht,hg⟩,hk⟩,hz⟩,hw⟩ := h₃
  obtain ⟨xs,hxs,hm⟩ := pick_mem I ha
  let f := commonAt e.g (primary e.tag e.g e.key) q
  have hX : rowSum f + insideSum f ≤ piece a.amounts x 12 := by
    have h := getX (hs xs hxs a hm x hx hz q.1 hk)
    rw [ht,hg] at h
    exact (byX _ _ _ _ h₁ q).trans h
  have hsy := hs xs hxs a hm y hy hw q.1 hk
  have hY := getY hsy
  obtain ⟨i,hi,_⟩ := hsy
  rw [ht,hg] at hY
  rw [ht] at hi
  change rowSum f + columnSum (fun u => f u 0) + insideSum f ≤ _
  rw [Nat.add_right_comm]
  unfold subtotal1
  apply Nat.add_le_add hX
  rw [← List.sum_toFinset _ (List.nodup_range)]
  rw [show (List.range 11).toFinset = range 11 by ext; simp]
  refine Finset.sum_le_sum fun v hv' => ?_
  have hu := Nat.succ_lt_succ (mem_range.mp hv')
  have hf := hY (v+1) hu
  unfold freeAt at hf
  rw [← sameY e.g e.tag y e.key h₂ v] at hf
  rw [ht,hi]
  apply rebate (P:=primary e.tag e.g e.key) hf
  rw [sameY e.g e.tag j e.key hj v,at_plane hi]
  exact onePoint hv Masked26.table _ hh hu (by omega) i
end
end CommonCorner26
#print axioms CommonCorner26.fromPoint
