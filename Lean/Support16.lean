import Fixed16

/-! Detect unreachable hinge indices using the digit exponents and the
integer thresholds only. A terminal digit pays for one or two adjacent
hinges. A transition propagates support below state 16 and at the
collapsed state 16. -/
namespace OddCoverInteger
open Finset OddCoverShape OddCoverSlots OddCoverAnalytic OddCoverGroups OddCoverSplit
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

def hingeSupport16 (k m s j : ℕ) : Bool :=
  if m < k then
    decide ((j = k/m ∧ (s = 0 ∨ m ≤ 1 ∨ k%m ≠ m-1)) ∨
      (j = k/m+1 ∧ s ≠ 0 ∧ 1 < m ∧ k%m ≠ 0))
  else j == 1

lemma blend_zero16 {k m s j : ℕ} (h : hingeSupport16 k m s j = false) :
    blend k m s (atom j) = 0 := by
  unfold hingeSupport16 at h
  unfold blend
  split_ifs at h ⊢
  · simp only [decide_eq_false_iff_not] at h
    rw [atom,if_neg (by tauto)]
  · simp only [decide_eq_false_iff_not] at h
    have h1 : (1-frac12 k m)*atom j (k/m) = 0 := by
      by_cases he : j = k/m
      · have hm : 1 < m := by omega
        have hk : k%m = m-1 := by omega
        have hu : ((m-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : m-1 ≠ 0)
        rw [frac12,if_neg (by omega),hk,div_self hu,sub_self,zero_mul]
      · rw [atom,if_neg he,mul_zero]
    rw [h1,zero_add]
    by_cases he : j = k/m+1
    · by_cases hm : 1 < m
      · have hk : k%m = 0 := by omega
        simp [frac12,hk]
      · interval_cases m <;> simp [frac12]
    · rw [atom,if_neg he,mul_zero]
  · simp only [beq_eq_false_iff_ne] at h
    rw [atom,if_neg h]

def branchSupport16 (d m : ℕ) (P : ℕ → Bool) : Bool :=
  P 16 || (List.range (15/m)).any (fun j => decide (d ≤ j) && P (m*(j+1)))

lemma collapse_zero16 {d m : ℕ} {P : ℕ → Bool} {G : ℕ → ℝ} {p : ℕ} {c : ℝ}
    (h : branchSupport16 d m P = false) (hh : ∀ n, P n = false → G n = 0) :
    collapse p c d m G = 0 := by
  simp only [branchSupport16,Bool.or_eq_false_iff] at h
  rw [collapse,hh _ h.1,mul_zero,add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hs : P (m*(j+1)) = false := by
    by_contra! h'
    have hy : (List.range (15/m)).any (fun j => decide (d ≤ j) && P (m*(j+1))) = true :=
      List.any_eq_true.mpr ⟨j,List.mem_range.mpr hu,by simp [hl,h']⟩
    exact Bool.false_ne_true (h.2.symm.trans hy)
  rw [hh _ hs,mul_zero]

def liveSupport16 (qs : List (ℕ × ℕ)) : Bool :=
  qs.any (fun q => decide (0 < q.2))

def chargeSupport16 : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | q::qs, m, s, j =>
    if liveSupport16 qs then
      branchSupport16 q.2 m (fun n => chargeSupport16 qs n (s+q.2) j)
    else decide (0 < q.2) && hingeSupport16 q.1 m s j

def supportData16 (qs : List Digit) := qs.map (fun q => (threshold q.p,q.e))

lemma live_iff16 (qs : List Digit) :
    liveSupport16 (supportData16 qs) = true ↔ ∃ r ∈ qs, 0 < r.e := by
  simp [liveSupport16,supportData16,List.any_eq_true]

lemma charge_zero16 (qs : List Digit) (m s j : ℕ)
    (h : liveSupport16 (supportData16 qs) = false ∨
      chargeSupport16 (supportData16 qs) m s j = false) :
    charge qs m s (atom j) = 0 := by
  induction qs generalizing m s with
  | nil => rfl
  | cons q qs ih =>
    rw [OddCoverSlots.charge]
    have hs : supportData16 (q::qs) = (threshold q.p,q.e)::supportData16 qs := rfl
    rw [hs,chargeSupport16] at h
    by_cases hv : liveSupport16 (supportData16 qs) = true
    · have he := (live_iff16 qs).mp hv
      rw [paid,if_neg (fun ht => ht.2 he),zero_add]
      apply collapse_zero16 (P:=fun n => chargeSupport16 (supportData16 qs) n (s+q.e) j)
      · have hl : liveSupport16 ((threshold q.p,q.e)::supportData16 qs) = true := by
          simp only [liveSupport16,List.any_cons] at *
          simp [hv]
        simpa only [hl,hv,if_true,Bool.true_eq_false,false_or] using h
      · exact fun n hn => ih n _ (.inr hn)
    · have hx : liveSupport16 (supportData16 qs) = false := by simpa using hv
      have hr : ∀ n, charge qs n (s+q.e) (atom j) = 0 := fun n => ih n _ (.inl hx)
      simp only [collapse,hr,mul_zero,sum_const_zero,add_zero]
      rw [paid]
      split
      · next ht =>
        have hl : liveSupport16 ((threshold q.p,q.e)::supportData16 qs) = true := by
          simp [liveSupport16,ht.1]
        have hh : hingeSupport16 (threshold q.p) m s j = false := by
          simpa [hl,hv,ht.1] using h
        rw [blend_zero16 hh,mul_zero,zero_div]
      · rfl

def tailSupport16 (v : Tail7) : List (ℕ × ℕ) :=
  [(4,v 1),(4,v 2),(6,v 3),(8,v 4),(12,v 5),(16,v 6)]

def possible16 (v : Tail7) (a : Bool) (i : Fin 16) : Bool :=
  if a then branchSupport16 (max 1 (v 0)) 1
    (fun m => chargeSupport16 (tailSupport16 v) m (v 0) (i.val+1))
  else decide (v 0 = 0) && chargeSupport16 (tailSupport16 v) 1 (v 0) (i.val+1)

theorem impossible16 (v : Tail7) (a : Bool) (i : Fin 16)
    (h : possible16 v a i = false) : part v a (atom (i.val+1)) = 0 := by
  have hv : tailSupport16 v = supportData16 (tailDigits v) := rfl
  unfold possible16 at h
  rw [hv] at h
  cases a
  · by_cases hd : v 0 = 0
    · simp only [part,Bool.false_eq_true,if_false,if_pos hd]
      apply charge_zero16
      right
      simpa [hd] using h
    · simp [part,hd]
  · simp only [part,if_true]
    simp only [if_true] at h
    exact collapse_zero16 h fun n hn => charge_zero16 _ n _ _ (.inr hn)

end OddCoverInteger
#print axioms OddCoverInteger.impossible16
