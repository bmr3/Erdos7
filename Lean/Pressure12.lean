import Private12
import Mathlib.NumberTheory.Divisors

/-!
# A lower bound on the number of private residue classes

Write the common period as A*B. For p dividing A but not B the moduli
(A*p)*d, indexed by d dividing B, are fresh. Each can cover one chosen
lift of a gap. If the number of gaps times p-1 is below the number of
divisors of B, this reduces the number of gaps strictly. Strong induction
allows arbitrarily many rounds without a bound on the exponent of p.
-/

namespace OddCoverPrivate
open Finset OddCoverBridge OddCoverForced

/-- The exceptional classes can have repetitions. The remaining moduli are
odd distinct divisors of A*B, avoiding the mandatory x. -/
theorem gap_pressure {x p B : ℕ} (h : Forced x) (hp : 1 < p) (hn : ¬p ∣ B)
    (n : ℕ) {A : ℕ} (hpA : p ∣ A) (hx : x ∣ A*B) (ho : Odd (A*B))
    (hr : (A*B).primeFactors.card ≤ 9)
    {ι α : Type} [Fintype ι] [Fintype α] {b : ι → ℤ} {q : ι → ℕ}
    (c : Partial x (A*B) b q) (s : α → ℤ) (hnα : Fintype.card α = n)
    (e : ∀ z : ℤ, (∀ j, ¬ z ≡ b j [ZMOD (q j : ℤ)]) →
      ∃ i, z ≡ s i [ZMOD ((A*B : ℕ) : ℤ)]) :
    B.divisors.card ≤ n * (p-1) := by
  classical
  induction n using Nat.strong_induction_on generalizing A ι α with
  | h n ih =>
    have ht0 : A*B ≠ 0 := by obtain ⟨t,ht⟩ := ho; omega
    obtain ⟨z,hz⟩ := gap h ho ht0 hr c
    obtain ⟨i,_⟩ := e z hz
    have npos : 0 < n := hnα ▸ Fintype.card_pos_iff.mpr ⟨i⟩
    by_contra! bad
    have hp0 : 0 < p := lt_trans Nat.zero_lt_one hp
    have hA : 0 < A := Nat.pos_of_ne_zero fun h0 => ht0 (by rw [h0, zero_mul])
    have hpT : p ∣ A*B := dvd_mul_of_dvd_left hpA B
    have hP : A*B ∣ (A*p)*B := Nat.mul_dvd_mul_right (dvd_mul_right A p) B
    have ho' : Odd ((A*p)*B) := by
      rw [mul_right_comm]
      exact ho.mul (ho.of_dvd_nat hpT)
    have hr' : ((A*p)*B).primeFactors.card ≤ 9 := by
      rw [mul_right_comm, Nat.primeFactors_mul ht0 hp0.ne',
        union_eq_left.mpr (Nat.primeFactors_mono hpT ht0)]
      exact hr
    let f : α × Fin p → ℤ := fun v => s v.1 + (A*B : ℕ) * (v.2.val : ℤ)
    have nc : #(univ : Finset (α × Fin p)) = n*p := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, hnα]
    obtain ⟨U,hU,hcU⟩ := exists_subset_card_eq
      (show min (n*p) B.divisors.card ≤ #(univ : Finset (α × Fin p)) by
        rw [nc]; exact min_le_left _ _)
    obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card U ≤ Fintype.card B.divisors by
        rw [Fintype.card_coe, Fintype.card_coe, hcU]; exact min_le_right _ _)
    let fresh : U → ℕ := fun v => A*p*(d v).val
    have fpos (v : U) : 1 < fresh v := by
      have hd : 0 < (d v).val := Nat.pos_of_mem_divisors (d v).property
      exact hp.trans_le ((Nat.le_mul_of_pos_left p hA).trans (Nat.le_mul_of_pos_right _ hd))
    have fdvd (v : U) : fresh v ∣ A*p*B :=
      Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (d v).property)
    have fnew (v : U) : ¬fresh v ∣ A*B := by
      intro he
      exact hn ((Nat.mul_dvd_mul_iff_left hA).mp ((dvd_mul_right (A*p) (d v).val).trans he))
    have finj : Function.Injective fresh := by
      intro v w hvw
      exact d.injective (Subtype.ext (Nat.mul_left_cancel (Nat.mul_pos hA hp0) hvw))
    let b' : ι ⊕ U → ℤ := Sum.elim b (fun v => f v)
    let q' : ι ⊕ U → ℕ := Sum.elim q fresh
    have c' : Partial x (A*p*B) b' q' := by
      constructor
      · rintro (j|v)
        · exact c.pos j
        · exact fpos v
      · rintro (j|v)
        · exact (c.divides j).trans hP
        · exact fdvd v
      · rintro (j|v) (k|w) h'
        · exact congrArg Sum.inl (c.inj h')
        · exact (fnew w ((show q j = fresh w from h') ▸ c.divides j)).elim
        · exact (fnew v ((show q k = fresh v from h'.symm) ▸ c.divides k)).elim
        · exact congrArg Sum.inr (finj h')
      · rintro (j|v) h'
        · exact c.missing j h'
        · exact fnew v ((show x = fresh v from h'.symm) ▸ hx)
    let V := (univ : Finset (α × Fin p)) \ U
    have lt : V.card < n := by
      unfold V
      rw [card_sdiff_of_subset hU, nc, hcU]
      rw [Nat.mul_sub, Nat.mul_one] at bad
      omega
    have e' : ∀ z : ℤ, (∀ j, ¬ z ≡ b' j [ZMOD (q' j : ℤ)]) →
        ∃ v : V, z ≡ f v [ZMOD ((A*p*B : ℕ) : ℤ)] := by
      intro z' hz'
      obtain ⟨i',hi'⟩ := e z' (fun j => hz' (.inl j))
      obtain ⟨k,hk⟩ := lift_class hp0 hi'
      have hf : z' ≡ f (i',k) [ZMOD ((A*p*B : ℕ) : ℤ)] := by
        rw [mul_right_comm A p B]
        exact hk
      have out : (i',k) ∉ U := by
        intro hin
        let v : U := ⟨(i',k),hin⟩
        exact hz' (.inr v) (hf.of_dvd (Int.natCast_dvd_natCast.mpr (fdvd v)))
      exact ⟨⟨(i',k),mem_sdiff.mpr ⟨mem_univ _,out⟩⟩, hf⟩
    have bound := ih V.card lt (dvd_mul_left p A) (hx.trans hP) ho' hr' c'
      (fun v : V => f v) (Fintype.card_coe V) e'
    exact bad.not_ge (bound.trans (Nat.mul_le_mul_right _ lt.le))

end OddCoverPrivate
#print axioms OddCoverPrivate.gap_pressure
