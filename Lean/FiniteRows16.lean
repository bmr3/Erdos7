import Window16
import Spatial16

/-! In the spatial obligations the price witnesses can be checked just
on 0 through 199 and on the constant one. This is an equivalence, using
the tariff slope estimate in one direction and the extension of the
finite table in the other. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
variable {F : Frame} {A : PriceArrays} {D M : ℕ} {W : Rule}
    {L : Grid → Tariff} {a : ℝ} {P : Price} {B : ℕ}

lemma priceWindow16_of_major (ha : 0 ≤ a) (hL : ∀ z, Positive (L z)) (hs : ShortSupport L)
    (h : Major F (scaledTariff a L) P D) (hc : PriceCap F P B) :
    PriceWindow16 F L a P D B := by
  refine ⟨fun z hz n _ => ⟨h.level z hz n,hc z hz n⟩,?_⟩
  intro z hz
  refine le_trans ?_ (slope_cap ha hL hs h hc)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_sup' (f := fun y => L y (fun _ => 1)) hz) ha) (Nat.cast_nonneg _)

theorem GoodArrays.finite16 (h : GoodArrays F W A D) (hc : ArrayCaps F A M) :
    ∃ b, FiniteArrays16 F W A b D M := by
  obtain ⟨m,n,b,ht,hl,hh,hr⟩ := hc
  exact ⟨⟨m,n,b⟩,ht,priceWindow16_of_major (by norm_num) (first_pos W) (support_first W) h.low hl,
    priceWindow16_of_major (by norm_num) (first_pos W) (support_first W) h.high hh,
    fun t => priceWindow16_of_major zero_le_one (full_pos W t) (support_full W t)
      (h.rest t) (hr t)⟩

end
end OddCoverCoarse

namespace OddCoverSummary
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverInteger
open OddCoverCoarse OddCoverSecondary OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 7500
attribute [local irreducible] coarseRows middleRows ordinaryRows

def FiniteInitial16 (F : Frame) (v : Places) (j : Quad) (u : ℕ) :=
  ∃ (W : Rule) (A : PriceArrays) (b : SlopeCaps16) (M : ℕ),
    (∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0) ∧
    (∀ z ∈ F.active, W.mass z = 1) ∧ FiniteArrays16 F W A b 1000000000 M ∧
    ∀ t, 120000 * fastBlend v t (baseCostN F A M j) ≤ u * fastBlend v t (reserveN F)

def FiniteLater16 (F : Frame) (v : Places) (j : Quad) (u f : ℕ) :=
  ∀ D : Site F, (D.row,D.col,D.bl) = v →
    ∃ (W : Rule) (w : Grid → ℕ) (A : PriceArrays) (b : SlopeCaps16) (M : ℕ),
    Weighs F W w ∧ (∀ l, Observes F W j l) ∧ FiniteArrays16 F W A b 1000000000 M ∧
    ∀ r, f ≤ OddCoverInteger.reserve D 0 w r ∧
      120000 * billN D 0 12 9 (vertexCode r) A M j none ≤ u * OddCoverInteger.reserve D 0 w r

def FiniteRow16 (tag x : ℕ) : Prop :=
  let k := idx x
  let F := frame16 k.1
  let v := decodeV16 k.2.2
  let j := decodeQ16 k.2.1
  if tag = 0 then FiniteInitial16 F v j (ceiling x)
  else FiniteLater16 F v j (ceiling x) (fund x)

def FiniteLeaf16 : Prop :=
  ∀ (D : Site F16) (hd : (D.row,D.col,D.bl) = decodeV16 47)
    (j : ℕ) (_ : j = 11 ∨ j = 151 ∨ j = 207) (p : Quad)
    (r : Record) (e : Entry) (w : ℕ)
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) (quadCode p).val r e w),
    ∃ (A : PriceArrays) (b : SlopeCaps16) (M : ℕ),
      FiniteArrays16 F16 (selector16 r (match_of_choice hd H) H.valid (decodeQ16 j) p)
        A b 1000000000 M ∧ recordGate D r e j p A M

theorem finite_initial_iff (F : Frame) (v : Places) (j : Quad) (u : ℕ) :
    FiniteInitial16 F v j u ↔ InitialBound F v j u := by
  constructor
  · rintro ⟨W,A,b,M,hw,hm,ha,hg⟩
    refine ⟨W,extendArrays16 A b,M,hw,hm,ha.sound.1,ha.sound.2,?_⟩
    rw [baseCostN_extend16]
    exact hg
  · rintro ⟨W,A,M,hw,hm,ha,hc,hg⟩
    obtain ⟨b,hb⟩ := ha.finite16 hc
    exact ⟨W,A,b,M,hw,hm,hb,hg⟩

theorem finite_later_iff (F : Frame) (v : Places) (j : Quad) (u f : ℕ) :
    FiniteLater16 F v j u f ↔ LaterBound F v j u f := by
  constructor
  · intro H D hd
    obtain ⟨W,w,A,b,M,hw,hs,ha,hg⟩ := H D hd
    refine ⟨W,w,extendArrays16 A b,M,hw,hs,ha.sound.1,ha.sound.2,?_⟩
    simpa only [billN_extend16] using hg
  · intro H D hd
    obtain ⟨W,w,A,M,hw,hs,ha,hc,hg⟩ := H D hd
    obtain ⟨b,hb⟩ := ha.finite16 hc
    exact ⟨W,w,A,b,M,hw,hs,hb,hg⟩

theorem finite_row_iff (tag x : ℕ) : FiniteRow16 tag x ↔ UpperRow tag x := by
  simp only [FiniteRow16,UpperRow,finite_initial_iff,finite_later_iff]

theorem finite_leaf_iff : FiniteLeaf16 ↔ LeafGate16 := by
  constructor
  · intro H D hd j hj p r e w h
    obtain ⟨A,b,M,ha,hg⟩ := H D hd j hj p r e w h
    refine ⟨extendArrays16 A b,M,ha.sound.1,ha.sound.2,?_⟩
    simpa only [recordGate,billN_extend16] using hg
  · intro H D hd j hj p r e w h
    obtain ⟨A,M,ha,hc,hg⟩ := H D hd j hj p r e w h
    obtain ⟨b,hb⟩ := ha.finite16 hc
    exact ⟨A,b,M,hb,hg⟩

structure FiniteSpatial16 : Prop where
  initial : ∀ x ∈ coarseRows, FiniteRow16 0 x
  middle : ∀ x ∈ middleRows, FiniteRow16 1 x
  ordinary : ∀ x ∈ ordinaryRows, FiniteRow16 2 x
  secondary : FiniteLeaf16

theorem finite_spatial_iff : FiniteSpatial16 ↔ Spatial16 :=
  ⟨fun h => ⟨fun x hx => (finite_row_iff _ _).mp (h.initial x hx),
    fun x hx => (finite_row_iff _ _).mp (h.middle x hx),
    fun x hx => (finite_row_iff _ _).mp (h.ordinary x hx),finite_leaf_iff.mp h.secondary⟩,
   fun h => ⟨fun x hx => (finite_row_iff _ _).mpr (h.initial x hx),
    fun x hx => (finite_row_iff _ _).mpr (h.middle x hx),
    fun x hx => (finite_row_iff _ _).mpr (h.ordinary x hx),finite_leaf_iff.mpr h.secondary⟩⟩

theorem rank_ten_of_finite_spatial (h : FiniteSpatial16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_spatial (finite_spatial_iff.mp h) c

end
end OddCoverSummary
#print axioms OddCoverSummary.finite_spatial_iff
#print axioms OddCoverSummary.rank_ten_of_finite_spatial
