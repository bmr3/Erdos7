import Select19
import Fewer19

/-! Count the original marks left by the two simultaneous restrictions
and the transport to a representative vertex. Each mark is one short
sum, with all its layer ceilings still in place. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes OddCoverRows18
open scoped Classical
noncomputable section

set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local irreducible] reps18 maps18 groups17

theorem retained_size (g : ℕ) (y : VertY) :
    (retain g y).card = if (selectY g y).isSome then 2 else 28 := by
  unfold retain
  cases h : selectY g y with
  | none => simp [VertY,Col,OddCoverShape.Block]
  | some j =>
    have hn := focus_ne (frame16 (g/560)).b j (pick_ok h).1
    simp [hn]

theorem size_per_row (g w : ℕ) (x : Row) :
    (∑ y : VertY, (marks g w (x,y)).card) =
      2 * (kept w x).length * size19 (flags g) := by
  have hk : (kept w x).Nodup := (List.nodup_finRange 5).filter _
  rw [← size_eq (frame16 (g/560)).b,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [marks,trimmed,card_product,card_univ,Fintype.card_fin,retained_size,
    List.toFinset_card_of_nodup hk,selectY,Nat.mul_assoc]

def work19 (L : List (ℕ × ℕ)) :=
  (L.map fun z => ((leaders19 z.1).map fun x =>
    ∑ y : VertY, (marks z.1 z.2 (x,y)).card).sum).sum

def volume (z : ℕ × ℕ) := 2 * leaderWeight19 z * size19 (flags z.1)

lemma volume_eq (g w : ℕ) (l : List Row) :
    (l.map fun x => ∑ y : VertY, (marks g w (x,y)).card).sum =
    2 * (l.map fun x => (kept w x).length).sum * size19 (flags g) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,
      size_per_row,Nat.mul_add,Nat.add_mul]

lemma work_eq (L : List (ℕ × ℕ)) : work19 L = (L.map volume).sum := by
  unfold work19
  simp_rw [volume_eq]
  rfl

theorem volume_maps : (maps18.map volume).sum = 1965532 := by decide +kernel
theorem volume_plain : (plain19.map volume).sum = 9776 := by decide +kernel

theorem count19 : (∑ r : Profile15, work19 (plans19 r)) = 53186676 := by
  unfold plans19
  rw [sum_plans19 fixed18 plain19 maps18 work19 profiles_card fixed18_count,
    work_eq,work_eq,volume_plain,volume_maps]

theorem savings19 :
    tables18.card * Fintype.card Places * Fintype.card Quad -
      (∑ r : Profile15, work19 (plans19 r)) = 168724524 := by
  rw [count19,tables18_count]
  simp [Places,Quad,Row,VertY,Col,OddCoverShape.Block]

end
end OddCoverRows19
#print axioms OddCoverRows19.count19
#print axioms OddCoverRows19.savings19
