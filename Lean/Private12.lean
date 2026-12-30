import Forced11
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Private residues of mandatory moduli

The coverage predicate, period and rank are those of Bridge11 and Forced11.
No assertion here that a particular modulus is mandatory is assumed globally.
-/

namespace OddCoverPrivate
open Finset OddCoverBridge OddCoverForced

variable {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}

/-- A witness covered only by the class with index i. -/
def Exclusive (a : Fin L → ℤ) (m : Fin L → ℕ) (i : Fin L) (z : ℤ) : Prop :=
  z ≡ a i [ZMOD (m i : ℤ)] ∧ ∀ j, z ≡ a j [ZMOD (m j : ℤ)] → j = i

theorem period_ne_zero (hc : Cover a m) : univ.lcm m ≠ 0 :=
  lcm_ne_zero_iff.mpr (fun j _ => (Nat.zero_lt_of_lt (hc.2.1 j)).ne')

theorem period_odd (hc : Cover a m) : Odd (univ.lcm m) := by
  have hp : ∀ s : Finset (Fin L), Odd (∏ j ∈ s, m j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s h ih => rw [prod_insert h]; exact (hc.2.2.1 k).mul ih
  exact (hp univ).of_dvd_nat (lcm_dvd (fun _ h => dvd_prod_of_mem m h))

/-- A family of distinct moduli dividing T, with x omitted. -/
structure Partial (x T : ℕ) {ι : Type} (b : ι → ℤ) (q : ι → ℕ) : Prop where
  pos : ∀ i, 1 < q i
  divides : ∀ i, q i ∣ T
  inj : Function.Injective q
  missing : ∀ i, q i ≠ x

theorem gap {x T : ℕ} (h : Forced x) (ho : Odd T) (ht : T ≠ 0)
    (hr : T.primeFactors.card ≤ 9) {ι : Type} [Fintype ι] {b : ι → ℤ} {q : ι → ℕ}
    (c : Partial x T b q) :
    ∃ z : ℤ, ∀ j, ¬ z ≡ b j [ZMOD (q j : ℤ)] := by
  by_contra! hh
  let e := (Fintype.equivFin ι).symm
  have cov : Cover (b ∘ e) (q ∘ e) := by
    refine ⟨?_, fun i => c.pos (e i), fun i => ho.of_dvd_nat (c.divides (e i)),
      c.inj.comp e.injective⟩
    intro z
    obtain ⟨j,hj⟩ := hh z
    exact ⟨e.symm j, by simpa using hj⟩
  have dv : univ.lcm (q ∘ e) ∣ T := lcm_dvd fun i _ => c.divides (e i)
  obtain ⟨i,hi⟩ := h cov ((card_le_card (Nat.primeFactors_mono dv ht)).trans hr)
  exact c.missing _ hi

theorem delete (hc : Cover a m) (i : Fin L) :
    Partial (m i) (univ.lcm m) (fun j : {k // k ≠ i} => a j)
      (fun j => m j) :=
  ⟨fun j => hc.2.1 j, fun _ => dvd_lcm (mem_univ _),
    fun _ _ h => Subtype.ext (hc.2.2.2 h), fun j h => j.2 (hc.2.2.2 h)⟩

theorem exclusive_iff (hc : Cover a m) (i : Fin L) (z : ℤ) :
    Exclusive a m i z ↔ ∀ j : {k // k ≠ i}, ¬ z ≡ a j [ZMOD (m j : ℤ)] := by
  constructor
  · exact fun he j hj => j.2 (he.2 _ hj)
  · intro hh
    have only (j : Fin L) (hj : z ≡ a j [ZMOD (m j : ℤ)]) : j = i := by
      by_contra hji
      exact hh ⟨j,hji⟩ hj
    obtain ⟨j,hj⟩ := hc.1 z
    exact ⟨by simpa [only j hj] using hj, only⟩

theorem witness (hc : Cover a m) (hr : (univ.lcm m).primeFactors.card ≤ 9)
    {i : Fin L} (h : Forced (m i)) : ∃ z, Exclusive a m i z := by
  obtain ⟨z,hz⟩ := gap h (period_odd hc) (period_ne_zero hc) hr (delete hc i)
  exact ⟨z, (exclusive_iff hc i z).mpr hz⟩

/-- Only the larger modulus needs to be mandatory. -/
theorem avoid_divisor (hc : Cover a m) (hr : (univ.lcm m).primeFactors.card ≤ 9)
    {i j : Fin L} (h : Forced (m i)) (d : m j ∣ m i) (ne : j ≠ i) :
    ¬ a i ≡ a j [ZMOD (m j : ℤ)] := by
  obtain ⟨z,hz⟩ := witness hc hr h
  exact fun ha => ne (hz.2 j ((hz.1.of_dvd (Int.natCast_dvd_natCast.mpr d)).trans ha))

theorem lift_class {z b : ℤ} {T p : ℕ} (hp : 0 < p) (h : z ≡ b [ZMOD (T : ℤ)]) :
    ∃ j : Fin p, z ≡ b + T * (j.val : ℤ) [ZMOD ((T*p : ℕ) : ℤ)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp h.symm
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have ha := Int.emod_nonneg k hp'.ne'
  have hb := Int.emod_lt_of_pos k hp'
  refine ⟨⟨(k % p).toNat, by omega⟩, ?_⟩
  rw [hk, Int.toNat_of_nonneg ha, Nat.cast_mul]
  exact ((Int.mod_modEq k (p : ℤ)).symm.mul_left').add_left b

end OddCoverPrivate
#print axioms OddCoverPrivate.witness
#print axioms OddCoverPrivate.avoid_divisor
