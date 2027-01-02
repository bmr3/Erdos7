import Batch27
namespace Exact27
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverInteger OddCoverReplay25 OddCoverBatch21
set_option maxRecDepth 48000
set_option maxHeartbeats 220000000
set_option Elab.async false
attribute [local irreducible] book price

def slices (q m t : Nat) :=
  let a := entry q m t
  (List.range (size q)).all fun l =>
    Panel26.slice a.1 l == priceAt q m t l false &&
    Panel26.slice a.2 l == priceAt q m t l true

theorem aligned : (List.range 15).all (fun q =>
    Masked26.weights.all fun m => (List.range 12).all (slices q m)) = true :=
  by decide +kernel

theorem pair_eq {m t q : ℕ} (hm : m ∈ Masked26.weights) (ht : t < 12) (hq : q < 15) :
    pair book q m t = entry q m t := by
  have h₁ : rank m < 5 ∧ massAt (rank m) = m := by
    simp only [Masked26.weights,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have ha : 60*q+12*rank m+t < book.size := by
    simp only [book,List.size_toArray,List.length_map,List.length_range]
    omega
  unfold pair
  rw [Array.getElem?_eq_getElem ha,Option.getD_some]
  simp only [book,List.getElem_toArray,List.getElem_map,List.getElem_range]
  rw [show (60*q+12*rank m+t)/60 = q by omega,
      show (60*q+12*rank m+t)/12%5 = rank m by omega,
      show (60*q+12*rank m+t)%12 = t by omega,h₁.2]

theorem aligned_at {m t q l : ℕ} (hm : m ∈ Masked26.weights) (ht : t < 12)
    (hq : q < 15) (hl : l < size q) :
    Panel26.slice (pair book q m t).1 l = priceAt q m t l false ∧
    Panel26.slice (pair book q m t).2 l = priceAt q m t l true := by
  rw [pair_eq hm ht hq]
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    aligned q (List.mem_range.mpr hq)) m hm) t (List.mem_range.mpr ht)
  simpa only [Bool.and_eq_true,beq_iff_eq] using List.all_eq_true.mp h l (List.mem_range.mpr hl)
end Exact27
#print axioms Exact27.aligned_at
