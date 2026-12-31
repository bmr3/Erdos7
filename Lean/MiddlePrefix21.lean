import InteriorProof21
import InteriorData21
import DirectCount20

/-! Application to all 209 middle entries and all vertices, before any
row identification. Only the low coarse price of the 88 jointly
positive layers is charged here. Keep the refined alternative available. -/
namespace OddCoverPrefix21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverAxes OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverVectors OddCoverDirect20
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000
set_option Elab.async false
attribute [local irreducible] vectorMiddle totals pairedMain18

def search (a : Entry) := totals.find? fun p => p.1 == a.info.key/140
def credit (a : Entry) := ((search a).getD (0,0)).2
def covered (a : Entry) := (search a).isSome && decide (credit a ≤ 455801468)

theorem coverage : vectorMiddle.all covered = true := by decide +kernel

lemma cost_credit {a : Entry} (ha : a ∈ vectorMiddle) :
    cost (grid (a.info.key/39200)) (markOf a) 216196296 = credit a ∧
    credit a ≤ 455801468 := by
  have h := List.all_eq_true.mp coverage a ha
  rw [covered,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨?_,h.2⟩
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h.1
  unfold search at hp
  have hm : p ∈ totals := List.mem_of_find?_eq_some hp
  have hk' := List.find?_some hp
  have hk : p.1 = a.info.key/140 := beq_iff_eq.mp hk'
  have he := List.all_eq_true.mp totals_ok p hm
  rw [check,beq_iff_eq,hk,Nat.div_div_eq_div_mul] at he
  rw [credit,search,hp]
  exact he

lemma center (a : Entry) (z : Grid) (hz : z ∈ (shapeOf a).active) :
    OddCoverVectors.weights (shapeOf a) (midEntry a.info.key) z = mainW z := by
  have H : ∀ i : Fin 17, ∀ k : Fin 3,
      (midEntry 0).w i.val k.val = if k = 1 then 1000 else 0 := by decide +kernel
  funext k
  rw [OddCoverVectors.weights,if_pos hz]
  exact H ⟨(shapeOf a).idx z,(shapeOf a).idx_lt z hz⟩ k

abbrev source (a : Entry) := midEntry a.info.key
abbrev knobs (a : Entry) := OddCoverVectors.weights (shapeOf a) (source a)
abbrev site (a : Entry) := leadingSite (shapeOf a) (leadOf a)
abbrev tariff (a : Entry) := firstPrice false (knobs a)

lemma centered (a : Entry) (z : Grid) (hz : z ∈ (shapeOf a).active) (n : ℕ) :
    tariff a z n = 216196296 * (n-2) := by
  have h := first_center17 false z n
  simp only [tariff,knobs,source,firstPrice,firstHinges,Hinges.cost,center a z hz] at h ⊢
  exact h

theorem middle_tail {a : Entry} (ha : a ∈ vectorMiddle) :
    (split (site a) (tariff a) (markOf a)).tail ≤ credit a :=
  (tail_bound (geometry _) (centered a) _ _).trans (cost_credit ha).1.le

theorem all_middle_interior {a : Entry} (ha : a ∈ vectorMiddle) (p : Cube) :
    firstSum (site a) 0 12 9 (vertexCode p) (tariff a) (markOf a) ≤
      edge (site a) (tariff a) (markOf a) p + credit a := by
  rw [first_eq]
  exact Nat.add_le_add_left (middle_tail ha) _

def middleBill (a : Entry) (p : Cube) :=
  let P := knobs a
  let q := markOf a
  let A := priceTable (directRule18 (shapeOf a) q) P rates16
  let M := massTable rates16 (used (shapeOf a) P)
  let k := vertexCode p
  min (edge (site a) (tariff a) q p + credit a)
      (secondSum (site a) 0 12 9 k A.low q) +
    higher (site a) 0 12 9 k A.high none +
    (∑ r, peakN (site a) 0 12 9 k (A.rest r)) + tailBill (shapeOf a).active.card 12 9 M

theorem bill_bound {a : Entry} (ha : a ∈ vectorMiddle) (p : Cube) :
    directBill a (source a) p ≤ middleBill a p :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (min_le_min (all_middle_interior ha p) le_rfl) le_rfl) le_rfl) le_rfl

def Middle21 : Prop :=
  ∀ a ∈ vectorMiddle, ∀ i ∈ keep a (source a), ∀ v : VertY,
    middleBill a (i,v) ≤ OddCoverDirect20.classCap a (source a) i v

theorem middle_sound (h : Middle21) (a : Entry) (ha : a ∈ vectorMiddle) :
    Reduced a (midEntry a.info.key) :=
  fun i hi v => (bill_bound ha _).trans (h a ha i hi v)

end
end OddCoverPrefix21
#print axioms OddCoverPrefix21.all_middle_interior
#print axioms OddCoverPrefix21.middle_sound
