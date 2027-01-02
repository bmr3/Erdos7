import Billing26
namespace OddCoverBridge26
open OddCoverSlots OddCoverInteger OddCoverShape OddCoverGroups OddCoverSymmetry25
open OddCoverLater25 OddCoverTail26.OddCoverReserve Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 40000
set_option Elab.async false

lemma sum_range26 {n : ℕ} (f : Fin n → ℕ) : ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]

def mixture (r : Profile15) (x y : ℕ) (w : Fin 3 → ℕ) (n : ℕ) :=
  ∑ k : Fin 3,
    let d := 203 - 49*k.val
    let m := d - (42*x + 6*y - 49*k.val)
    up (∑ i : Fin 16, (rates16 r k false i * m + rates16 r k true i * d) *
      w k * (n-(i.val+1))) (d*1000)

def baseCharge (b : Bool) (w : Fin 3 → ℕ) (n : ℕ) :=
  ∑ k : Fin 3, up (∑ i : Fin 16,
    (if i.val = k.val then OddCoverTail26.firstRate b k * w k else 0) * (n-(i.val+1))) 1000

def xval (e : Entry) (z : Grid) := (decodeQ16 e.xi7).score (frame16 e.shape) z
def yval (e : Entry) (z : Grid) :=
  if e.extra < 280 then (decodeQ16 e.extra).score (frame16 e.shape) z else 0
def weight (e : Entry) (z : Grid) (k : Fin 3) :=
  e.w (OddCoverTail26.index e.shape z) k.val

theorem mixture_eq (r : Profile15) (e : Entry) (z : Grid) (n : ℕ) :
    OddCoverTail26.continuation (OddCoverTail26.tag (slotIndex r)) e z n =
      mixture r (xval e z) (yval e z) (weight e z) n := by
  simp only [OddCoverTail26.continuation,sum_range26,later_rate,mixture,xval,yval,weight]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul,Nat.mul_comm 1000]
  apply congrArg (fun t => up t ((203 - 49*k.val)*1000))
  exact sum_congr rfl fun i _ => Nat.mul_right_comm _ _ _

theorem base_eq (b : Bool) (e : Entry) (z : Grid) (n : ℕ) :
    OddCoverTail26.first b e z n = baseCharge b (weight e z) n := by
  rw [OddCoverTail26.first,sum_range26,baseCharge]
  refine sum_congr rfl fun k _ => ?_
  let j : Fin 16 := ⟨k.val,by omega⟩
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp only [j,if_true,weight]
    rfl
  intro i _ h
  rw [if_neg (show i.val ≠ k.val from fun e => h (Fin.ext e)), Nat.zero_mul]

def expanded (e : Entry) (v : ℕ) : WeightedBills where
  low := OddCoverTail26.weigh e v (fun z => baseCharge false (weight e z))
  high := OddCoverTail26.weigh e v (fun z => baseCharge true (weight e z))
  rest := fun r => OddCoverTail26.weigh e v
    (fun z => mixture r (xval e z) (yval e z) (weight e z))
  tail := OddCoverTail26.tail e

theorem expanded_fits (e : Entry) (v g : ℕ) :
    Fits g (expanded e v) (OddCoverTail26.site e v) := by
  refine ⟨?_,?_,?_,rfl⟩
  · intro u _ t _ z _ n _
    simp only [expanded,OddCoverTail26.site,OddCoverTail26.weigh,base_eq]
  · intro u _ t _ z _ n _
    simp only [expanded,OddCoverTail26.site,OddCoverTail26.weigh,base_eq]
  · intro r u _ t _ z _ n _
    simp only [expanded,OddCoverTail26.site,OddCoverTail26.weigh,mixture_eq]

end
end OddCoverBridge26
#print axioms OddCoverBridge26.expanded_fits
