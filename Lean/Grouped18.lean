import LeafReduce18

/-! The expensive part of a secondary bill depends on the attached row,
not on its column. An upper bound on its high peak can be used throughout,
including inside the discount. The resulting test is equivalent to the
individual inequalities, even when the discount vanishes. -/
namespace OddCoverVectors
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
attribute [local irreducible] vectorLeaf linked18

structure Invoice18 (F : Frame) where
  site : Site F
  stage : ℕ
  vertex : Fin 140
  prices : PriceArrays
  mass : ℕ
  firstMark : Quad

namespace Invoice18
variable {F : Frame} (I : Invoice18 F)

def peak := peakN I.site I.stage 12 9 I.vertex I.prices.high

def base := OddCoverInteger.cap I.site I.stage 12 9 I.vertex I.prices.low I.firstMark +
  (∑ b, peakN I.site I.stage 12 9 I.vertex (I.prices.rest b)) +
  tailBill F.active.card 12 9 I.mass

def rebate (m : ℕ) (o : Option Quad) :=
  match o with
  | none => 0
  | some p => 6 * (m - OddCoverInteger.cap I.site I.stage 12 9 I.vertex I.prices.high p) / 7

def due (o : Option Quad) :=
  billN I.site I.stage 12 9 I.vertex I.prices I.mass I.firstMark o

lemma exact_cost (o : Option Quad) :
    I.due o + I.rebate I.peak o = I.base + I.peak := by
  cases o <;> simp only [due,billN,higher,creditCost,rebate,base,peak] <;> omega

/-- Increasing the upper bound for the high peak can also increase the
discount, but by no more than the increase of the peak itself. -/
lemma upper_cost (o : Option Quad) {m : ℕ} (h : I.peak ≤ m) :
    I.due o + I.rebate m o ≤ I.base + m := by
  have he := I.exact_cost o
  cases o <;> simp only [rebate] at he ⊢ <;> omega

end Invoice18

def leafInvoice18 (r : Record) (e : OddCoverReserve.Entry) (t : Places) : Invoice18 F16 :=
  ⟨leafSite18 r, r.stage, vertexCode t, priceTable (columnRule18 r) (leafW e) rates16,
    massTable rates16 (used F16 (leafW e)), decodeQ16 r.j⟩

def allowance18 (r : Record) (k : ℕ) (t : Places) := cap (entryAt18 (leafField r k).key) t

def GroupedCaps18 : Prop :=
  ∀ (r : Record) (e : OddCoverReserve.Entry) (w : ℕ), (r,e,w) ∈ linked18 → ∀ t : Places,
    let I := leafInvoice18 r e t
    ∃ m b : ℕ, I.peak ≤ m ∧ I.base + m ≤ b ∧
      ∀ k ∈ positions18 r, allowance18 r k t < b →
        b ≤ allowance18 r k t + I.rebate m (leafOption18 r k)

theorem grouped_iff_columns18 : GroupedCaps18 ↔ ColumnCaps18 := by
  constructor
  · intro h r0 e0 w0 k0 hk t
    obtain ⟨⟨r,e,w⟩,hw,ha⟩ := List.mem_flatMap.mp hk
    obtain ⟨k,hpos,he⟩ := List.mem_map.mp ha
    change ((r,e,w),k) = ((r0,e0,w0),k0) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := he
    obtain ⟨m,b,hm,hb,hd⟩ := h _ _ _ hw t
    have hu := ((leafInvoice18 r e t).upper_cost (leafOption18 r k) hm).trans hb
    change (leafInvoice18 r e t).due (leafOption18 r k) ≤ allowance18 r k t
    by_cases hs : allowance18 r k t < b
    · have := hd _ hpos hs
      omega
    · omega
  · intro h r e w hw t
    let I := leafInvoice18 r e t
    refine ⟨I.peak,I.base + I.peak,le_rfl,le_rfl,?_⟩
    intro k hk _
    have hx : ((r,e,w),k) ∈ columns18 :=
      List.mem_flatMap.mpr ⟨_,hw,List.mem_map.mpr ⟨k,hk,rfl⟩⟩
    have hu : I.due (leafOption18 r k) ≤ allowance18 r k t := h r e w k hx t
    exact (I.exact_cost (leafOption18 r k)).symm.le.trans (Nat.add_le_add_right hu _)

theorem common_count18 : linked18.length * 140 = 14980 := by
  unfold linked18
  decide +kernel

end
end OddCoverVectors
#print axioms OddCoverVectors.grouped_iff_columns18
#print axioms OddCoverVectors.common_count18
