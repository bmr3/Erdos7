import CornerProof26

/-! Geometric interpretation of the packed corner. At u=v=0 the eight
projections reduce to the value at the original mark. Each coordinate
of the payment word is therefore checked against a sum plus its exact
largest admissible increment, including the original rounding. -/
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns primary

lemma corner_raw {e : Entry} (h : check e = true) (q : Quad) :
    candidate (frame16 (e.g/560)) (primary e.tag e.g e.key 0 0) q.1 0 0 q.2 ≤
      120 * piece e.amounts (quadIndex q) 0 := by
  let F := frame16 (e.g/560)
  let f := primary e.tag e.g e.key 0 0
  let x := base F q.1 0 0 q.2
  let j := quadIndex q
  let xs := (cells25 e.g).map (info e)
  let p := clean ((e.amounts[0]?).getD 0)
  have hv : verify xs (120*p) = true := h
  have hh : ∀ r ∈ xs, r.1 = true → Fits r.2.1 K ∧ Fits r.2.2 K := by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact fun h₀ => (info_spec h₀).1
  obtain ⟨hs,a,ha,hb⟩ := verify_sound hv hh _ (quadIndex_lt q)
  have hm (z : Grid) (hz : z ∈ cells25 e.g) : info e z ∈ xs :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have h₀ : value F f x ≤ (xs.map fun r => digit r.2.1 j).sum := by
    unfold value
    change ∑ z ∈ (frame16 (e.g/560)).active, f z (x z) ≤ _
    rw [← cells_set]
    apply le_trans (listUpper _ _)
    unfold xs
    rw [List.map_map]
    apply le_of_eq
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    exact ((info_spec (hs _ (hm z hz))).2 q).1.symm
  have h₁ : gain F f x 1 ≤ a := by
    apply Finset.sup_le
    intro z hz
    have hz' : z ∈ cells25 e.g := List.mem_toFinset.mp (by rw [cells_set]; exact hz)
    have hj := hb _ (hm z hz')
    obtain ⟨h1,h2⟩ := (info_spec (hs _ (hm z hz'))).2 q
    rw [h1,h2] at hj
    exact hj
  have h₂ : Fits p W := fun _ hi => clean_ok _ _ hi
  have he := (fits_mul (k:=120) (d:=120) h₂ le_rfl (by decide)).2 _ (quadIndex_lt q)
  exact le_trans (Nat.add_le_add h₀ h₁) (ha.trans he).le

def CornerBound (e : Entry) := ∀ q : Quad,
    commonAt e.g (primary e.tag e.g e.key) q 0 0 ≤ piece e.amounts (quadIndex q) 0

theorem check_sound {e : Entry} (h : check e = true) : CornerBound e := by
  intro q
  have h₀ := corner_raw h q
  unfold commonAt coarse
  simp only [joinN,Nat.zero_mul,Nat.add_zero,project_all]
  change up _ 120 ≤ _
  unfold up
  rw [Nat.div_le_iff_le_mul (by decide : 0 < 120),Nat.mul_comm _ 120]
  omega

theorem joint_from_three {e : Entry} {q : Quad} {i : Fin 39} (hc : CornerBound e)
    (hi : plane e.tag = i.val)
    (h : let p := decodeV16 e.key
         let f := commonAt e.g (rate e.g (lane i) p) q
         let a := jointEdge e.g p i q
         let z := piece e.amounts (quadIndex q)
         rowSum f ≤ z 1 ∧ columnSum a ≤ z 2 ∧ insideSum f ≤ z 3) : JointPieces e q := by
  have hx := hc q
  rw [at_plane hi, jointEdge_eq _ _ _ _ (by decide : 0 < 12)] at hx
  exact ⟨i,hi,hx,h⟩
end
end CommonCorner26
#print axioms CommonCorner26.check_sound
#print axioms CommonCorner26.joint_from_three
