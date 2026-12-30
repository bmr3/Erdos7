import Measure17

/-! Match the last positive digit. At every earlier axis the local
payment vanishes and only an expectation remains. -/
namespace OddCoverLight
open Finset OddCoverSlots OddCoverAnalytic OddCoverGroups OddCoverSplit OddCoverShape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def AxisN.real (q : AxisN) : Digit := ⟨q.p,ev q.c,q.e⟩

def valid (q : AxisN) : Prop :=
  0 < q.p ∧ q.c.n ≤ q.c.d*q.p ∧ q.k = threshold q.p ∧ q.k < q.p-1

lemma valid_data (v : Tail7) : ∀ q ∈ data v, valid q := by
  intro q h
  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [valid,make,threshold]

lemma map_data (v : Tail7) : (data v).map AxisN.real = tailDigits v := by
  simp only [data,List.map_cons,List.map_nil,AxisN.real,ev_make,tailDigits]
  norm_num

lemma live (qs : List AxisN) :
    qs.any (fun q => decide (0 < q.e)) = true ↔ ¬dormant (qs.map AxisN.real) := by
  simp [List.any_eq_true,dormant,AxisN.real,Nat.pos_iff_ne_zero]

lemma ev_award (q : AxisN) (qs : List Digit) (h : valid q) (hs : dormant qs)
    (m s i : ℕ) : ev (award q m s i) = paid q.real qs m s (atom i) := by
  obtain ⟨hp,_,hk,hu⟩ := h
  unfold dormant at hs
  by_cases he : 0 < q.e
  · simp only [award,ev_times,ev_make,ev_blendN,paid,AxisN.real,hs,he,not_false_eq_true,and_self,
      if_true,geom,denom,← hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hu.le,
      Nat.cast_sub hp,Nat.cast_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp [award,paid,AxisN.real,he]

lemma ev_bill (qs : List AxisN) (hv : ∀ q ∈ qs, valid q) (m s i : ℕ) :
    ev (bill qs m s i) = OddCoverSlots.charge (qs.map AxisN.real) m s (atom i) := by
  induction qs generalizing m s with
  | nil => exact ev_zero
  | cons q qs ih =>
    have hq := hv q (List.mem_cons_self ..)
    have ht : ∀ q ∈ qs, valid q := fun q h => hv q (List.mem_cons_of_mem _ h)
    rw [bill,List.map_cons,OddCoverSlots.charge]
    split
    · next hc =>
      have hh : ∃ t ∈ qs.map AxisN.real, 0 < t.e := by
        simpa only [dormant,not_not] using (live qs).mp hc
      rw [paid,if_neg (fun h => h.2 hh),zero_add]
      exact ev_stepN q.p q.c hq.1 hq.2.1 q.e m _ _ (fun n => ih ht n (s+q.e))
    · next hc =>
      have hh : dormant (qs.map AxisN.real) := by
        by_contra hd
        exact hc ((live qs).mpr hd)
      rw [ev_award q _ hq hh]
      simp [collapse,charge_dormant hh]

theorem ev_part (v : Tail7) (a : Bool) (i : ℕ) :
    ev (partN v a i) = part v a (atom i) := by
  rw [partN,part,← map_data]
  have hg := ev_bill _ (valid_data v)
  split
  · have h := ev_stepN 7 (make 7 1) (by decide) (by decide) (max 1 (v 0)) 1
      (fun m => bill (data v) m (v 0) i)
      (fun m => OddCoverSlots.charge ((data v).map AxisN.real) m (v 0) (atom i)) (fun n => hg n _ i)
    norm_num only [ev_make,Nat.cast_ofNat,Nat.cast_one,div_one] at h
    exact h
  · split
    · next hv => rw [hv]; exact hg _ _ _
    · exact ev_zero

end
end OddCoverLight
#print axioms OddCoverLight.ev_bill
#print axioms OddCoverLight.ev_part
