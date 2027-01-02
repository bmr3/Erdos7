import Profile26
import PriceDefs26
import SourceRates26
import Mathlib.Data.Fintype.EquivFin

/-! Relate the original 39 profile indices and coefficients to the later
tables. Recover a bill in the order and truncation convention of Invoice16. -/
namespace OddCoverBridge26
open OddCoverSlots OddCoverInteger OddCoverShape OddCoverGroups OddCoverSymmetry25
open OddCoverLater25 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option Elab.async false

lemma light_card : lightTags.card = 27 := by
  have h : Set.InjOn lightVec lightPairs := by
    intro p hp q hq he
    have hj := congrArg tagMask he
    rw [tagMask_eq,tagMask_eq] at hj
    have eq : ∀ p q, p ∈ lightPairs → q ∈ lightPairs → pairMask p = pairMask q → p = q :=
      by decide +kernel
    exact eq p q hp hq hj
  rw [lightTags,card_image_of_injOn h]
  decide +kernel

theorem later_tag (r : Profile15) : OddCoverTail26.tag (slotIndex r) = code r := by
  simp only [OddCoverTail26.tag,slotIndex,OddCoverBatch21.ledger_lane,Option.getD_some]
  rfl

theorem slot_bijective : Function.Bijective slotIndex := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro x y h
    apply code_inj
    rw [← later_tag,← later_tag,h]
  · simp [Profile15,Residual,light_card]

theorem all_profiles (f : Fin 39 → ℕ) :
    (∑ r : Profile15, f (slotIndex r)) = ((List.finRange 39).map f).sum := by
  rw [← List.sum_toFinset _ (List.nodup_finRange 39), List.toFinset_finRange]
  exact Fintype.sum_equiv (Equiv.ofBijective slotIndex slot_bijective) _ _ (fun _ => rfl)

theorem later_book (r : Profile15) (b : Bool) (i : Fin 16) :
    OddCoverTail26.book (code r) b i = bookEntry r b i := by
  cases r with
  | inl v =>
    change OddCoverTail26.book (tagMask v.val) b i = _
    rw [OddCoverTail26.book,if_pos (short v)]
    rfl
  | inr t =>
    have eq : ∀ t : Residual, ∀ b : Bool, ∀ i : Fin 16,
        OddCoverTail26.book (code (.inr t)) b i = bookEntry (.inr t) b i := by
      decide +kernel
    exact eq t b i

theorem later_rate (r : Profile15) (k : Fin 3) (b : Bool) (i : Fin 16) :
    OddCoverTail26.coefficient (OddCoverTail26.tag (slotIndex r)) k b i =
      rates16 r k b i := by
  rw [later_tag]
  have d : 7*(5-k.val) = fracDen k := by unfold fracDen; omega
  simp only [OddCoverTail26.coefficient, later_book,d,rates16,rounded,fracNum]
  rw [Nat.mul_right_comm 1000000000, Nat.mul_comm ((bookEntry r b i).2+1)]
  rfl

theorem agree_best {g : ℕ} {P Q : Table} (h : Agree g P Q) (q : Quad) :
    bestBill g P q = bestBill g Q q := by
  refine congrArg₂ min (h.marked q) ?_
  refine Finset.sup_congr rfl fun y hy => layers_eq fun u hu v hv => ?_
  exact congrArg (fun n => up n (denX u * denY v)) (h.refined_eq hu hv q y hy)

theorem agree_peak {g : ℕ} {P Q : Table} (h : Agree g P Q) :
    peak g P = peak g Q := Finset.sup_congr rfl fun q _ => agree_best h q

structure WeightedBills where
  low : Table
  high : Table
  rest : Profile15 → Table
  tail : ℕ

def Fits (g : ℕ) (B : WeightedBills) (G : Geometry) : Prop :=
  Agree g B.low G.low ∧ Agree g B.high G.highT ∧
  (∀ r, Agree g (B.rest r) (G.mid (slotIndex r))) ∧ B.tail = G.tail

def weightedCost (g : ℕ) (B : WeightedBills) (q : Quad) (o : Option Quad) :=
  let m := peak g B.high
  let high := match o with
    | none => m
    | some z => m - 6 * (m - bestBill g B.high z) / 7
  bestBill g B.low q + high + (∑ r, peak g (B.rest r)) + B.tail

theorem invoice_eq {g : ℕ} {B : WeightedBills} {G : Geometry}
    (h : Fits g B G) (j : ℕ) (sel : Option (Fin 280)) :
    weightedCost g B (decodeQ16 j) (sel.map (fun k => decodeQ16 k.val)) =
      withMark g j G sel := by
  have hm : (∑ r, peak g (B.rest r)) =
      ((List.finRange 39).map fun i => peak g (G.mid i)).sum := by
    rw [← all_profiles]
    exact sum_congr rfl fun r _ => agree_peak (h.2.2.1 r)
  cases sel with
  | none =>
    simp only [weightedCost,Option.map_none,withMark,commonPart,rates,
      agree_best h.1,agree_peak h.2.1,hm,h.2.2.2]
    omega
  | some k =>
    simp only [weightedCost,Option.map_some,withMark,commonPart,rates,
      agree_best h.1,agree_peak h.2.1,agree_best h.2.1,hm,h.2.2.2]
    omega

theorem invoice_none {g : ℕ} {B : WeightedBills} {G : Geometry}
    (h : Fits g B G) (j : ℕ) :
    weightedCost g B (decodeQ16 j) none = commonPart g j G + peak g G.highT := by
  simpa only [Option.map_none,withMark,Nat.sub_self,Nat.mul_zero,Nat.zero_div,Nat.sub_zero]
    using invoice_eq h j none

end
end OddCoverBridge26
#print axioms OddCoverBridge26.later_rate
#print axioms OddCoverBridge26.all_profiles
#print axioms OddCoverBridge26.invoice_eq
