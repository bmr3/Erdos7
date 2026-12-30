import WordReserves17
import LeafFunds17
import DirectVectors17
import JoinBlend17
import Rates17

/-! The remaining inequalities concern only upper costs on a single
vertex. No rate comparison, reserve assertion, blending inequality or
maximization over the 140 residual vertices is an input to these lemmas. -/
namespace OddCoverVectors
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
attribute [local irreducible] vectorMain vectorMiddle vectorLeaf ordinaryRows middleRows
  OddCoverReserve.ordinary OddCoverReserve.rowsOrd

abbrev shapeOf (a : Entry) := frame16 (a.info.key/39200)
abbrev markOf (a : Entry) := decodeQ16 (a.info.key/140%280)
abbrev leadOf (a : Entry) := decodeV16 (a.info.key%140)
def cap (a : Entry) (t : Places) := OddCoverPacked.slot (cost a.packed) (vertexCode t).val

def weights (F : Frame) (e : OddCoverReserve.Entry) : Weights16 :=
  fun z k => if z ∈ F.active then e.w (F.idx z) k.val else 0

lemma total_active {F : Frame} (e : OddCoverReserve.Entry) {z : Grid} (hz : z ∈ F.active) :
    totalW (weights F e) z = e.weight (F.idx z) := by
  simp only [totalW,weights,hz,if_true,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  unfold OddCoverReserve.Entry.weight
  rw [Nat.add_assoc]
  rfl

variable {a : Entry} {e : OddCoverReserve.Entry} {w : ℕ}

theorem Source.small (h : Source a e w) : smallW (weights (shapeOf a) e) := by
  intro z
  by_cases hz : z ∈ (shapeOf a).active
  · rw [total_active e hz]
    have hh : e.shape = (shapeOf a).shape := by
      unfold shapeOf
      rw [← h.1]
      exact (encode16 ⟨e.shape,h.2.1⟩).2.symm
    have hs := ((shapeOf a).idx_spec z hz).1
    rw [← hh] at hs
    exact h.2.2.2.2.2.1.1 _ hs
  · simp [totalW,weights,hz]

/-- Knobs whose weights vanish on every active cell can be dropped. -/
def used (F : Frame) (p : Weights16) := univ.filter fun k => ∃ z ∈ F.active, p z k ≠ 0

theorem uses (F : Frame) (p : Weights16) : UsesKnobs F p (used F p) := by
  intro z hz k hk
  by_contra he
  exact hk (mem_filter.mpr ⟨mem_univ _,z,hz,he⟩)

def DirectCap (a : Entry) (e : OddCoverReserve.Entry) (w : ℕ) (h : Source a e w) : Prop :=
  let p := weights (shapeOf a) e
  let q := markOf a
  let A := priceTable (basicRule (shapeOf a) q 1 p h.small) p rates16
  let M := massTable rates16 (used (shapeOf a) p)
  ∀ D : Site (shapeOf a), (D.row,D.col,D.bl) = leadOf a → ∀ t : Places,
    billN D 0 12 9 (vertexCode t) A M q none ≤ cap a t

theorem direct_paid (h : Source a e w) (hu : Attained a) (hc : DirectCap a e w h) :
    directTest rates16 (shapeOf a) (leadOf a) (markOf a) a.info.upper a.info.lower := by
  let p := weights (shapeOf a) e
  refine ⟨p,h.small,used _ p,uses _ p,?_⟩
  intro D hd t
  apply hu.apply (vertexCode t) (hc D hd t)
  rw [h.2.2.2.2.2.2 (vertexCode t)]
  exact (word_reserve (h.matches D hd) h.2.2.2.2.2.1 (totalW p)
    (fun _ hz => total_active e hz) t).ge

theorem price_paid {x tag : ℕ} (ht : tag ≠ 0) (he : a.info = rowField x)
    (h : Source a e w) (hu : Attained a) (hc : DirectCap a e w h) :
    priceTest rates16 tag x := by
  have hd := direct_paid h hu hc
  unfold shapeOf leadOf markOf at hd
  rw [he] at hd
  simp only [priceTest,if_neg ht]
  exact hd

def LeafCaps : Prop :=
  ∀ (D : Site F16) (hd : (D.row,D.col,D.bl) = decodeV16 47)
    (j : ℕ) (_ : j = 11 ∨ j = 151 ∨ j = 207) (p : Quad)
    (r : Record) (e : OddCoverReserve.Entry) (w : ℕ)
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) (quadCode p).val r e w),
    let W := selector16 r (match_of_choice hd H) H.valid (decodeQ16 j) p
    let A := priceTable W (leafW e) rates16
    let M := massTable rates16 (used F16 (leafW e))
    ∀ a ∈ vectorLeaf, a.info = leafField r (position r (quadCode p).val) →
      ∀ t : Places, billN D r.stage 12 9 (vertexCode t) A M (decodeQ16 j) (some p) ≤ cap a t

theorem leaf_paid (hc : LeafCaps) : leafTest rates16 := by
  intro D hd j hj p r e w H
  obtain ⟨a,ha,he,hu,hr⟩ := leaf_attained H.link _ (position_lt H.checked)
  refine ⟨used F16 (leafW e),uses _ _,?_⟩
  intro t
  have hf := word_reserve (match_of_choice hd H) H.valid (weight16 e) (fun _ _ => rfl) t
  have hb := (hu.apply (vertexCode t) (hc D hd j hj p r e w H a ha he t)
    ((hr _).trans hf.symm).le).2
  rw [he] at hb
  simp only [leafField,ratio_position] at hb
  exact hb

structure Inner17 : Prop where
  initial : OddCoverPacked.CostCaps17 rates16
  middle : ∀ a ∈ vectorMiddle, ∀ h : Source a (midEntry a.info.key) (midWord a),
    DirectCap a (midEntry a.info.key) (midWord a) h
  ordinary : ∀ a ∈ vectorMain, ∀ e w, (e,w) ∈ OddCoverReserve.ordinary.zip OddCoverReserve.rowsOrd →
    ∀ h : Source a e w, DirectCap a e w h
  secondary : LeafCaps

theorem checks_of_inner17 (h : Inner17) : Checks16 rates16 := by
  refine ⟨OddCoverPacked.initial_of_costs h.initial,?_,?_,leaf_paid h.secondary⟩
  · intro x hx
    obtain ⟨a,ha,he,hu⟩ := middle_attained hx
    exact price_paid (by decide) he (source_middle ha) hu (h.middle a ha _)
  · intro x hx
    obtain ⟨a,ha,he,hu⟩ := ordinary_attained hx
    obtain ⟨e,w,hz,hs⟩ := source_main ha
    exact price_paid (by decide) he hs hu (h.ordinary a ha e w hz hs)

theorem layouts_of_inner17 (h : Inner17) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_checks17 (checks_of_inner17 h)

theorem rank_ten_of_inner17 (h : Inner17)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_checks17 (checks_of_inner17 h) c

end
end OddCoverVectors
#print axioms OddCoverVectors.checks_of_inner17
#print axioms OddCoverVectors.rank_ten_of_inner17
#check OddCoverVectors.rank_ten_of_inner17
