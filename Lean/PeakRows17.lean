import ScanLink17

/-! Exact largest stated ceilings for the two initial branches. -/
namespace OddCoverPacked
open OddCoverSummary
set_option maxRecDepth 24000
set_option maxHeartbeats 4400000
set_option Elab.async false

def top17 (b : ℕ) := if b = 0 then 999537074 else 999991505

def boundedWord (x : ℕ) := decide (ceiling x ≤ top17 (discount x))

def Below (xs : List ℕ) := ∀ x ∈ xs, ceiling x ≤ top17 (discount x)

lemma below_append {xs ys : List ℕ} (hx : Below xs) (hy : Below ys) : Below (xs++ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

def boundedWordChunk : ℕ → ℕ → Bool
  | 0,_ => true
  | m+1,z => boundedWord (z%524288000000000) && boundedWordChunk m (z/524288000000000)

def boundedWordList : List OddCoverSummary.Block → Bool
  | [] => true
  | (m,z)::xs => boundedWordChunk m z && boundedWordList xs

lemma below_digits (m z : ℕ) (h : boundedWordChunk m z = true) : Below (digits 0 m z) := by
  induction m generalizing z with
  | zero => simp [Below,digits]
  | succ n ih =>
    rw [boundedWordChunk,Bool.and_eq_true] at h
    intro x hx
    rw [digits,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact of_decide_eq_true h.1
    · exact ih _ h.2 x hx

lemma below_rows (xs : List OddCoverSummary.Block) (h : boundedWordList xs = true) :
    Below (rows 0 xs) := by
  induction xs with
  | nil => simp [Below,rows]
  | cons q xs ih =>
    obtain ⟨m,z⟩ := q
    rw [boundedWordList,Bool.and_eq_true] at h
    rw [rows]
    exact below_append (below_digits m z h.1) (ih h.2)

private theorem cap0 : Below (rows 0 coarse0) :=
  below_rows _ (by decide +kernel)

private theorem cap1 : Below (rows 0 coarse1) :=
  below_rows _ (by decide +kernel)

private theorem cap2 : Below (rows 0 coarse2) :=
  below_rows _ (by decide +kernel)

private theorem cap3 : Below (rows 0 coarse3) :=
  below_rows _ (by decide +kernel)

private theorem cap4 : Below (rows 0 coarse4) :=
  below_rows _ (by decide +kernel)

private theorem cap5 : Below (rows 0 coarse5) :=
  below_rows _ (by decide +kernel)

private theorem cap6 : Below (rows 0 coarse6) :=
  below_rows _ (by decide +kernel)

private theorem cap7 : Below (rows 0 coarse7) :=
  below_rows _ (by decide +kernel)

private theorem cap8 : Below (rows 0 coarse8) :=
  below_rows _ (by decide +kernel)

private theorem cap9 : Below (rows 0 coarse9) :=
  below_rows _ (by decide +kernel)

private theorem cap10 : Below (rows 0 coarse10) :=
  below_rows _ (by decide +kernel)

private theorem cap11 : Below (rows 0 coarse11) :=
  below_rows _ (by decide +kernel)

private theorem cap12 : Below (rows 0 coarse12) :=
  below_rows _ (by decide +kernel)

private theorem cap13 : Below (rows 0 coarse13) :=
  below_rows _ (by decide +kernel)

private theorem cap14 : Below (rows 0 coarse14) :=
  below_rows _ (by decide +kernel)

private theorem cap15 : Below (rows 0 coarse15) :=
  below_rows _ (by decide +kernel)

private theorem cap16 : Below (rows 0 coarse16) :=
  below_rows _ (by decide +kernel)

private theorem cap17 : Below (rows 0 coarse17) :=
  below_rows _ (by decide +kernel)

private theorem cap18 : Below (rows 0 coarse18) :=
  below_rows _ (by decide +kernel)

private theorem cap19 : Below (rows 0 coarse19) :=
  below_rows _ (by decide +kernel)

private theorem cap20 : Below (rows 0 coarse20) :=
  below_rows _ (by decide +kernel)

private theorem cap21 : Below (rows 0 coarse21) :=
  below_rows _ (by decide +kernel)

private theorem cap22 : Below (rows 0 coarse22) :=
  below_rows _ (by decide +kernel)

private theorem cap23 : Below (rows 0 coarse23) :=
  below_rows _ (by decide +kernel)

private theorem cap24 : Below (rows 0 coarse24) :=
  below_rows _ (by decide +kernel)

private theorem cap25 : Below (rows 0 coarse25) :=
  below_rows _ (by decide +kernel)

private theorem cap26 : Below (rows 0 coarse26) :=
  below_rows _ (by decide +kernel)

private theorem cap27 : Below (rows 0 coarse27) :=
  below_rows _ (by decide +kernel)

private theorem cap28 : Below (rows 0 coarse28) :=
  below_rows _ (by decide +kernel)

private theorem cap29 : Below (rows 0 coarse29) :=
  below_rows _ (by decide +kernel)

private theorem cap30 : Below (rows 0 coarse30) :=
  below_rows _ (by decide +kernel)

private theorem cap31 : Below (rows 0 coarse31) :=
  below_rows _ (by decide +kernel)

private theorem cap32 : Below (rows 0 coarse32) :=
  below_rows _ (by decide +kernel)

private theorem cap33 : Below (rows 0 coarse33) :=
  below_rows _ (by decide +kernel)

private theorem cap34 : Below (rows 0 coarse34) :=
  below_rows _ (by decide +kernel)

private theorem cap35 : Below (rows 0 coarse35) :=
  below_rows _ (by decide +kernel)

private theorem cap36 : Below (rows 0 coarse36) :=
  below_rows _ (by decide +kernel)

private theorem cap37 : Below (rows 0 coarse37) :=
  below_rows _ (by decide +kernel)

private theorem cap38 : Below (rows 0 coarse38) :=
  below_rows _ (by decide +kernel)

private theorem cap39 : Below (rows 0 coarse39) :=
  below_rows _ (by decide +kernel)

private theorem cap40 : Below (rows 0 coarse40) :=
  below_rows _ (by decide +kernel)

theorem below_all : Below coarseRows :=
  (below_append (below_append (below_append (below_append (below_append cap0
    cap1)
    (below_append cap2
    (below_append cap3
    cap4)))
    (below_append (below_append cap5
    cap6)
    (below_append cap7
    (below_append cap8
    cap9))))
    (below_append (below_append (below_append cap10
    cap11)
    (below_append cap12
    (below_append cap13
    cap14)))
    (below_append (below_append cap15
    cap16)
    (below_append cap17
    (below_append cap18
    cap19)))))
    (below_append (below_append (below_append (below_append cap20
    cap21)
    (below_append cap22
    (below_append cap23
    cap24)))
    (below_append (below_append cap25
    cap26)
    (below_append cap27
    (below_append cap28
    cap29))))
    (below_append (below_append (below_append cap30
    cap31)
    (below_append cap32
    (below_append cap33
    cap34)))
    (below_append (below_append cap35
    (below_append cap36
    cap37))
    (below_append cap38
    (below_append cap39
    cap40))))))

lemma peak36 : 262022646943703 ∈ coarseRows := by
  have h : 262022646943703 ∈ rows 0 coarse36 := by decide +kernel
  simp only [coarseRows,List.mem_append]
  exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))))

lemma peak15 : 524285773194111 ∈ coarseRows := by
  have h : 524285773194111 ∈ rows 0 coarse15 := by decide +kernel
  simp only [coarseRows,List.mem_append]
  exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl h)))))

theorem attained_top {d : ℕ} (hd : d < 2) :
    ∃ x ∈ coarseRows, discount x = d ∧ ceiling x = top17 d := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
  · exact ⟨_,peak36,by decide +kernel⟩
  · exact ⟨_,peak15,by decide +kernel⟩

end OddCoverPacked
#print axioms OddCoverPacked.below_all
#print axioms OddCoverPacked.attained_top
