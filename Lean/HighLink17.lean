import SliceTest17
import Bands17
import ResCenter17

/-! Apply the certified 174 entries per shape to the central tariff
in the initial coarse cost. Only the term for the later powers of
seven has been replaced. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverInteger OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def firstPart (F : Frame) (j : Quad) (p : Cube) :=
  (cut 1 11 8 (hingeLayer F (fun _ => 216196296) j)).eval p +
    cutMax 1 11 8 (hingeLayer F (fun _ => 36032716)) p

theorem firstPart_eq (W : Rule) (T : TableRates) (F : Frame) (j : Quad) (p : Cube) :
    rawShort F 12 9 (priceTable W mainW T).low j p +
      rawPeak F 12 9 (priceTable W mainW T).high p = firstPart F j p := by
  have he : (priceTable W mainW T).high = hingeTwo (fun _ => 36032716) :=
    funext fun z => funext fun n => center_high17 W T z n
  have hl : (priceTable W mainW T).low = hingeTwo (fun _ => 216196296) :=
    funext fun z => funext fun n => center_low17 W T z n
  rw [he,hl,hinge_short,hinge_peak]
  rfl

def costAt (W : Rule) (T : TableRates) (F : Frame) (M : ℕ) (j : Quad) (p : Cube) :=
  firstPart F j p +
    (∑ k, cutMax 1 11 8 (coarseLayer (early F) ((priceTable W mainW T).rest k)) p) +
    tailBill F.active.card 12 9 M

theorem costAt_eq (W : Rule) (T : TableRates) (F : Frame) (M : ℕ) (j : Quad) (p : Cube) :
    baseCostN F (priceTable W mainW T) M j p = costAt W T F M j p := by
  simp only [baseCostN,rawPrior,costAt,firstPart_eq]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (sum_congr rfl (fun _ _ => rawPeak_eq _ _ _))) rfl

def data (i : Fin 6) : Fields :=
  ![bounds0,bounds1,bounds2,bounds3,bounds4,bounds5] i

lemma data_pass (i : Fin 6) : (data i).pass := by
  fin_cases i
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5

lemma fields_match (i : Fin 6) : (frame16 i.val).b = (data i).b ∧
    (frame16 i.val).r = (data i).r ∧ (frame16 i.val).c = (data i).c := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

def highBill (i : Fin 6) (p : Cube) := (data i).totals.eval p

theorem central_high_le (W : Rule) (T : TableRates) (i : Fin 6) (p : Cube) :
    rawPeak (frame16 i.val) 12 9 (priceTable W mainW T).high p ≤ highBill i p := by
  have he : (priceTable W mainW T).high = hingeTwo (fun _ => 36032716) :=
    funext fun z => funext fun n => center_high17 W T z n
  rw [he]
  obtain ⟨hb,hr,hc⟩ := fields_match i
  exact Fields.high (a:=data i) (F:=frame16 i.val) (data_pass i) hb hr hc p

theorem centralClass_le (W : Rule) (T : TableRates) (F : Frame) (p : Cube) :
    rawPeak F 12 9 (priceTable W mainW T).high p ≤ classMax F (fun _ => 36032716) p := by
  have he : (priceTable W mainW T).high = hingeTwo (fun _ => 36032716) :=
    funext fun z => funext fun n => center_high17 W T z n
  rw [he]
  exact classMax_le F _ p

theorem centralBands_le (W : Rule) (T : TableRates) (F : Frame) (p : Cube) :
    rawPeak F 12 9 (priceTable W mainW T).high p ≤ bandMax F (fun _ => 36032716) p :=
  (centralClass_le W T F p).trans (bandMax_bound _ _ _)

def partialCost (W : Rule) (T : TableRates) (i : Fin 6) (M : ℕ) (j : Quad) (p : Cube) :=
  let F := frame16 i.val
  let A := priceTable W mainW T
  rawShort F 12 9 A.low j p + highBill i p +
    (∑ k, rawPeak F 12 9 (A.rest k) p) + tailBill F.active.card 12 9 M

theorem partialCost_le (W : Rule) (T : TableRates) (i : Fin 6) (M : ℕ) (j : Quad) (p : Cube) :
    baseCostN (frame16 i.val) (priceTable W mainW T) M j p ≤ partialCost W T i M j p := by
  unfold baseCostN rawPrior partialCost
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (central_high_le W T i p) _) _) _

end
end OddCoverAxes
#print axioms OddCoverAxes.costAt_eq
#print axioms OddCoverAxes.central_high_le
#print axioms OddCoverAxes.centralClass_le
#print axioms OddCoverAxes.centralBands_le
#print axioms OddCoverAxes.partialCost_le
