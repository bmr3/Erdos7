import Envelope23

/-! Pruning the gain part only. The linear sum of the initial prices
still uses every cell, with multiplicity. -/
namespace OddCoverEnvelope23

def addType (c : Bool) (q : ℕ) (xs : List ℕ) : List ℕ :=
  if xs.any (fun t => t == q || dominates c t q) then xs
  else q :: xs.filter (fun t => !(dominates c q t))

def reduce (c : Bool) : List ℕ → List ℕ
  | [] => []
  | q :: qs => addType c q (reduce c qs)

private theorem addType_sub (c : Bool) (q : ℕ) (xs : List ℕ) :
    ∀ i ∈ addType c q xs, i ∈ q :: xs := by
  intro i hi
  unfold addType at hi
  split at hi
  · exact List.mem_cons_of_mem _ hi
  · rcases List.mem_cons.mp hi with e|e
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp e).1

private theorem addType_cover (c : Bool) (q : ℕ) (xs : List ℕ) :
    ∀ i ∈ q :: xs, ∃ t ∈ addType c q xs, t = i ∨ dominates c t i = true := by
  intro i hi
  unfold addType
  split
  · rename_i h
    rcases List.mem_cons.mp hi with rfl|he
    · simpa only [List.any_eq_true,Bool.or_eq_true,beq_iff_eq] using h
    · exact ⟨i,he,.inl rfl⟩
  · rcases List.mem_cons.mp hi with rfl|he
    · exact ⟨i,List.mem_cons.mpr (.inl rfl),.inl rfl⟩
    by_cases h : dominates c q i = true
    · exact ⟨q,List.mem_cons.mpr (.inl rfl),.inr h⟩
    · refine ⟨i,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨he,?_⟩),.inl rfl⟩
      simp [h]

theorem reduce_sub (c : Bool) (xs : List ℕ) : ∀ i ∈ reduce c xs, i ∈ xs := by
  induction xs with
  | nil => simp [reduce]
  | cons q xs ih =>
    intro i hi
    rcases List.mem_cons.mp (addType_sub c q (reduce c xs) i hi) with e|e
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (ih i e)

theorem reduce_iff {c : Bool} {j i : ℕ} (hj : j < levels c) (hi : i < 39)
    (xs : List ℕ) (valid : ∀ t ∈ xs, t < count c) (cap : ℕ) :
    (∀ t ∈ xs, gain c t j i ≤ cap) ↔
      (∀ t ∈ reduce c xs, gain c t j i ≤ cap) := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have hv : ∀ t ∈ q :: reduce c xs, t < count c := by
      intro t ht
      apply valid
      rcases List.mem_cons.mp ht with e|e
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem _ (reduce_sub c xs t e)
    have hp := retain_iff hj hi _ _ hv
      (addType_sub c q (reduce c xs)) (addType_cover c q (reduce c xs)) cap
    refine Iff.trans ?_ hp
    simp only [List.forall_mem_cons, ih (fun t ht => valid t (List.mem_cons_of_mem _ ht))]

end OddCoverEnvelope23
#print axioms OddCoverEnvelope23.reduce_iff
