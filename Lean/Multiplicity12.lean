import Pressure12
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Private residues modulo the original lcm, without changing the rank. -/
namespace OddCoverPrivate
open Finset OddCoverBridge OddCoverForced

variable {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}

/-- Numbering by representatives in the interval [0,Q). -/
noncomputable def privateSet (a : Fin L → ℤ) (m : Fin L → ℕ) (i : Fin L) :
    Finset (Fin (univ.lcm m)) := by
  classical
  exact univ.filter (fun z => Exclusive a m i z.val)

theorem mem_privateSet {i : Fin L} {z : Fin (univ.lcm m)} :
    z ∈ privateSet a m i ↔ Exclusive a m i z.val := by
  classical
  simp [privateSet]

theorem private_representative (hc : Cover a m) {i : Fin L} {z : ℤ}
    (h : Exclusive a m i z) :
    ∃ r : privateSet a m i, z ≡ r.val.val [ZMOD ((univ.lcm m : ℕ) : ℤ)] := by
  let Q := univ.lcm m
  have hq : 0 < Q := Nat.pos_of_ne_zero (period_ne_zero hc)
  have hp : (0 : ℤ) < Q := by exact_mod_cast hq
  have ha := Int.emod_nonneg z hp.ne'
  have hb := Int.emod_lt_of_pos z hp
  let r : Fin Q := ⟨(z % Q).toNat, by omega⟩
  have he : (r.val : ℤ) ≡ z [ZMOD (Q : ℤ)] := by
    dsimp [r]
    rw [Int.toNat_of_nonneg ha]
    exact Int.mod_modEq _ _
  have he' (j : Fin L) := he.of_dvd
    (Int.natCast_dvd_natCast.mpr (show m j ∣ Q from dvd_lcm (mem_univ j)))
  have hmem : r ∈ privateSet a m i := by
    apply mem_privateSet.mpr
    exact ⟨(he' i).trans h.1, fun j hj => h.2 j ((he' j).symm.trans hj)⟩
  exact ⟨⟨r,hmem⟩, he.symm⟩

theorem private_pressure (hc : Cover a m) (hr : (univ.lcm m).primeFactors.card ≤ 9)
    {i : Fin L} (h : Forced (m i)) {p A B : ℕ} (hp : 1 < p) (hpA : p ∣ A) (hn : ¬p ∣ B)
    (hq : A*B = univ.lcm m) :
    B.divisors.card ≤ (privateSet a m i).card * (p-1) := by
  have cd : Partial (m i) (A*B) (fun j : {k // k ≠ i} => a j)
      (fun j => m j) := by rw [hq]; exact delete hc i
  refine gap_pressure h hp hn _ hpA (by rw [hq]; exact dvd_lcm (mem_univ i))
    (by rw [hq]; exact period_odd hc) (by rw [hq]; exact hr)
    cd (fun r : privateSet a m i => (r.val.val : ℤ)) (Fintype.card_coe _) ?_
  intro z hz
  rw [hq]
  exact private_representative hc ((exclusive_iff hc i z).mpr hz)

theorem private_divisors (hc : Cover a m) (hr : (univ.lcm m).primeFactors.card ≤ 9)
    {i : Fin L} (h : Forced (m i)) {p D : ℕ} (hp : p.Prime) (hpQ : p ∣ univ.lcm m)
    (hd : D ∣ univ.lcm m) (hco : D.Coprime p) :
    D.divisors.card ≤ (privateSet a m i).card * (p-1) := by
  let Q := univ.lcm m
  have hQ : Q ≠ 0 := period_ne_zero hc
  let A := p ^ Q.factorization p
  let B := Q / A
  have he : A*B = Q := Nat.mul_div_cancel'
    ((hp.pow_dvd_iff_le_factorization hQ).mpr le_rfl)
  have ha : p ∣ A := dvd_pow_self p (hp.factorization_pos_of_dvd hQ hpQ).ne'
  have hb : ¬p ∣ B := by
    intro hbp
    apply Nat.pow_succ_factorization_not_dvd hQ hp
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left A hbp).trans he.dvd
  have hb0 : B ≠ 0 := fun eq => hb (eq ▸ dvd_zero p)
  have hbD : D ∣ B := (hco.pow_right (Q.factorization p)).dvd_of_dvd_mul_left (he.symm ▸ hd)
  exact (card_le_card (Nat.divisors_subset_of_dvd hb0 hbD)).trans
    (private_pressure hc hr h hp.one_lt ha hb he)

private theorem count_primes (p k : ℕ) (hp : p.Prime) :
    (p^k).divisors.card = k+1 := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

private theorem count_prime (p : ℕ) (hp : p.Prime) :
    p.divisors.card = 2 := by simpa using count_primes p 1 hp

theorem count_1728 : (Nat.divisors 26984012180125).card = 1728 := by
  rw [show 26984012180125 = (5:ℕ)^3 * (7^2 * (11^2 * (13^2 * (17 * (19 * (23 * 29)))))) by decide]
  rw [Nat.Coprime.card_divisors_mul (m := 5^3) (n := 7^2 * (11^2 * (13^2 * (17 * (19 * (23 * (29))))))) (by decide)]
  rw [Nat.Coprime.card_divisors_mul (m := 7^2) (n := 11^2 * (13^2 * (17 * (19 * (23 * (29)))))) (by decide)]
  rw [Nat.Coprime.card_divisors_mul (m := 11^2) (n := 13^2 * (17 * (19 * (23 * (29))))) (by decide)]
  rw [Nat.Coprime.card_divisors_mul (m := 13^2) (n := 17 * (19 * (23 * (29)))) (by decide)]
  rw [Nat.Coprime.card_divisors_mul (m := 17) (n := 19 * (23 * (29))) (by decide)]
  rw [Nat.Coprime.card_divisors_mul (m := 19) (n := 23 * (29)) (by decide)]
  rw [Nat.Coprime.card_divisors_mul (m := 23) (n := 29) (by decide)]
  rw [count_primes 5 3 (by decide)]
  rw [count_primes 7 2 (by decide)]
  rw [count_primes 11 2 (by decide)]
  rw [count_primes 13 2 (by decide)]
  rw [count_prime 17 (by decide)]
  rw [count_prime 19 (by decide)]
  rw [count_prime 23 (by decide)]
  rw [count_prime 29 (by decide)]

/-- Every mandatory modulus has at least 864 private residues mod Q, given
the explicit divisibility hypothesis.  Here 3^5 is only needed to provide
a factor 3; the exact height of 3 may be arbitrarily large. -/
theorem private_864 (hc : Cover a m) (hr : (univ.lcm m).primeFactors.card ≤ 9)
    {i : Fin L} (h : Forced (m i)) (hD : 6557114959770375 ∣ univ.lcm m) :
    864 ≤ (privateSet a m i).card := by
  have bound := private_divisors hc hr h (show Nat.Prime 3 by decide)
    ((show 3 ∣ 6557114959770375 by decide).trans hD)
    ((show 26984012180125 ∣ 6557114959770375 by decide).trans hD) (by decide)
  rw [count_1728] at bound
  omega

end OddCoverPrivate
#print axioms OddCoverPrivate.private_divisors
#print axioms OddCoverPrivate.private_864
