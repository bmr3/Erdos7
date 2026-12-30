import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Reducción aritmética de la cobertura impar al perfil mínimo

La compresión usa la lectura de las cifras de una base menor en una base mayor.
El vector de profundidades se conserva íntegro. No se impone cota a sus entradas.
-/

namespace OddCoverBridge

def Cover {L : ℕ} (a : Fin L → ℤ) (m : Fin L → ℕ) : Prop :=
  (∀ z : ℤ, ∃ k, z ≡ a k [ZMOD (m k : ℤ)]) ∧
  (∀ k, 1 < m k) ∧ (∀ k, Odd (m k)) ∧ Function.Injective m

def IsGrid {n L : ℕ} (p : Fin n → ℕ) (d : Fin L → Fin n → ℕ) : Prop :=
  ∃ t : Fin L → Fin n → ℕ, Function.Injective d ∧
    (∀ k, d k ≠ 0) ∧
    ∀ x : Fin n → ℕ, ∃ k, ∀ j, x j ≡ t k j [MOD p j ^ d k j]

def Grid {n : ℕ} (p : Fin n → ℕ) : Prop :=
  ∃ (L : ℕ) (d : Fin L → Fin n → ℕ), IsGrid p d

private theorem odd_prod {L : ℕ} {m : Fin L → ℕ} (ho : ∀ k, Odd (m k)) (s : Finset (Fin L)) :
    Odd (∏ k ∈ s, m k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s h ih => rw [Finset.prod_insert h]; exact (ho k).mul ih

theorem to_grid_exact {n L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card = n) :
    ∃ p : Fin n → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧ p j ≠ 2) ∧
      Set.range p = ↑(Finset.univ.lcm m).primeFactors ∧
      IsGrid p (fun k j => (m k).factorization (p j)) := by
  obtain ⟨hc, hm, ho, hi⟩ := c
  let Q := Finset.univ.lcm m
  have hm0 (k) : m k ≠ 0 := (Nat.zero_lt_of_lt (hm k)).ne'
  have hQ : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun k _ => hm0 k)
  have hmQ (k) : m k ∣ Q := Finset.dvd_lcm (Finset.mem_univ k)
  have hodd : Odd Q := (odd_prod ho Finset.univ).of_dvd_nat
    (Finset.lcm_dvd (fun _ h => Finset.dvd_prod_of_mem m h))
  let e := Q.primeFactors.orderEmbOfFin hr
  let p : Fin n → ℕ := e
  have mem (j) : p j ∈ Q.primeFactors := Finset.orderEmbOfFin_mem _ _ j
  have hp (j) := Nat.prime_of_mem_primeFactors (mem j)
  refine ⟨p, e.strictMono, fun j => ⟨hp j, hodd.ne_two_of_dvd_nat
    (Nat.dvd_of_mem_primeFactors (mem j))⟩, Finset.range_orderEmbOfFin _ _, ?_⟩
  let d := fun k j => (m k).factorization (p j)
  let t := fun k (_ : Fin n) => (a k % (m k : ℤ)).toNat
  have prod (k) : ∏ j, p j ^ d k j = m k := by
    let f := fun r => r ^ (m k).factorization r
    change ∏ j, f (e.toEmbedding j) = m k
    rw [← Finset.prod_map, Finset.map_orderEmbOfFin_univ]
    have sub := Nat.primeFactors_mono (hmQ k) hQ
    rw [← Finset.prod_subset sub (f := f)]
    · exact Nat.factorization_prod_pow_eq_self (hm0 k)
    · intro r hrQ hrm
      have hd : ¬ r ∣ m k := fun h => hrm
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hrQ, h, hm0 k⟩)
      simp [f, Nat.factorization_eq_zero_of_not_dvd hd]
  change IsGrid p d
  refine ⟨t, ?_, ?_, ?_⟩
  · intro k l h
    apply hi
    rw [← prod k, ← prod l, h]
  · intro k hk
    have h := prod k
    simp [hk] at h
    exact (hm k).ne h
  · intro x
    let powers := fun j => p j ^ Q.factorization (p j)
    obtain ⟨z, hz⟩ := Nat.chineseRemainderOfFinset x powers Finset.univ
      (fun i _ => pow_ne_zero _ (hp i).ne_zero)
      (fun i _ j _ hij => Nat.coprime_pow_primes _ _ (hp i) (hp j) (e.injective.ne hij))
    obtain ⟨k, hk⟩ := hc z
    refine ⟨k, fun j => ?_⟩
    have h1 : z ≡ t k j [MOD m k] := by
      apply Int.natCast_modEq_iff.mp
      unfold t
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hm0 k)))]
      simpa only [Int.ModEq, Int.emod_emod] using hk
    have h2 : p j ^ d k j ∣ m k :=
      ((hp j).pow_dvd_iff_le_factorization (hm0 k)).mpr le_rfl
    have h3 : p j ^ d k j ∣ powers j :=
      pow_dvd_pow (p j) (((Nat.factorization_le_iff_dvd (hm0 k) hQ).mpr (hmQ k)) (p j))
    exact ((hz j (Finset.mem_univ j)).symm.of_dvd h3).trans (h1.of_dvd h2)

theorem to_grid {n L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card = n) :
    ∃ p : Fin n → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧ p j ≠ 2) ∧
      Set.range p = ↑(Finset.univ.lcm m).primeFactors ∧ Grid p := by
  obtain ⟨p, hs, hp, he, g⟩ := to_grid_exact c hr
  exact ⟨p, hs, hp, he, L, _, g⟩

private def liftBase (a b x : ℕ) : ℕ := Nat.ofDigits b (Nat.digits a x)

private theorem liftBase_reflects {a b d x y : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (h : liftBase a b x ≡ liftBase a b y [MOD b ^ d]) : x ≡ y [MOD a ^ d] := by
  let u := fun z => Nat.digits a z ++ List.replicate d 0
  have small (z) : ∀ v ∈ u z, v < a := by
    intro v hv
    rcases List.mem_append.mp hv with h' | h'
    · exact Nat.digits_lt_base ha h'
    · have h0 := (List.mem_replicate.mp h').2
      omega
  have large (z) : ∀ v ∈ u z, v < b := fun v hv => lt_of_lt_of_le (small z v hv) hab
  have hb := lt_of_lt_of_le ha hab
  have eval (z) : liftBase a b z % b ^ d = Nat.ofDigits b ((u z).take d) := by
    rw [← Nat.ofDigits_mod_pow_eq_ofDigits_take d (by omega : 0 < b) (u z) (large z)]
    simp only [u, Nat.ofDigits_append_replicate_zero, liftBase]
  have eq : (u x).take d = (u y).take d := by
    apply Nat.ofDigits_inj_of_len_eq hb
    · simp only [List.length_take, u, List.length_append, List.length_replicate]
      omega
    · exact fun l hl => large x l (List.mem_of_mem_take hl)
    · exact fun l hl => large y l (List.mem_of_mem_take hl)
    · rw [← eval, ← eval]
      exact h
  have recov (z) : z % a ^ d = Nat.ofDigits a ((u z).take d) := by
    rw [← Nat.ofDigits_mod_pow_eq_ofDigits_take d (by omega : 0 < a) (u z) (small z)]
    simp only [u, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  rw [Nat.ModEq, recov x, recov y, eq]

def extend {r n L : ℕ} (_ : r ≤ n) (d : Fin L → Fin r → ℕ)
    (k : Fin L) (j : Fin n) : ℕ := if hj : j.val < r then d k ⟨j.val, hj⟩ else 0

/-- Compresión simultánea, incluyendo ampliación por coordenadas de profundidad cero. -/
theorem compress_exact {r n L : ℕ} {d : Fin L → Fin r → ℕ} {p : Fin r → ℕ} {q : Fin n → ℕ}
    (hr : r ≤ n) (hq : ∀ j, 1 < q j) (h : ∀ i, q (Fin.castLE hr i) ≤ p i)
    (g : IsGrid p d) : IsGrid q (extend hr d) := by
  classical
  obtain ⟨t, hi, hn, hc⟩ := g
  let D := fun k (j : Fin n) => if hj : j.val < r then d k ⟨j.val, hj⟩ else 0
  have D_eq (k) (i : Fin r) : D k (Fin.castLE hr i) = d k i := by simp [D]
  let f := fun (x : Fin n → ℕ) i =>
    liftBase (q (Fin.castLE hr i)) (p i) (x (Fin.castLE hr i))
  let Hits := fun k (x : Fin n → ℕ) => ∀ i, f x i ≡ t k i [MOD p i ^ d k i]
  let T := fun k => if h : ∃ x, Hits k x then Classical.choose h else 0
  change IsGrid q D
  refine ⟨T, ?_, ?_, ?_⟩
  · intro k l hkl
    apply hi
    funext i
    rw [← D_eq k i, ← D_eq l i, hkl]
  · intro k hk
    apply hn k
    funext i
    rw [← D_eq k i, hk]
    rfl
  · intro x
    obtain ⟨k, hk⟩ := hc (f x)
    have ex : ∃ y, Hits k y := ⟨x, hk⟩
    have ht : Hits k (T k) := by
      simp only [T, dif_pos ex]
      exact Classical.choose_spec ex
    refine ⟨k, fun j => ?_⟩
    by_cases hj : j.val < r
    · let i : Fin r := ⟨j.val, hj⟩
      have hji : j = Fin.castLE hr i := rfl
      rw [hji, D_eq]
      exact liftBase_reflects (hq _) (h i) ((hk i).trans (ht i).symm)
    · simp [D, hj, Nat.ModEq, Nat.mod_one]

theorem compress {r n : ℕ} {p : Fin r → ℕ} {q : Fin n → ℕ}
    (hr : r ≤ n) (hq : ∀ j, 1 < q j) (h : ∀ i, q (Fin.castLE hr i) ≤ p i)
    (g : Grid p) : Grid q := by
  obtain ⟨L, d, hg⟩ := g
  exact ⟨L, _, compress_exact hr hq h hg⟩

theorem compress_same {n L : ℕ} {p q : Fin n → ℕ} {d : Fin L → Fin n → ℕ}
    (hq : ∀ j, 1 < q j) (h : ∀ i, q i ≤ p i) (g : IsGrid p d) : IsGrid q d := by
  have hsame : extend (le_refl n) d = d := by funext k i; simp [extend]
  rw [← hsame]
  exact compress_exact (le_refl n) hq h g

def model (s t : ℕ) : Fin 9 → ℕ := ![3,5,7,11,13,17,19,s,t]

def minimal : Fin 9 → ℕ := model 23 29

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

private theorem next_prime :
    ∀ i : Fin 9, ∀ p : Fin 30, p.val.Prime → p.val ≠ 2 →
      (i.val = 0 ∨ minimal ⟨i.val-1, by omega⟩ < p.val) → minimal i ≤ p.val := by
  decide +kernel

theorem dominates {n : ℕ} {p : Fin n → ℕ} (hr : n ≤ 9)
    (hs : StrictMono p) (hp : ∀ j, (p j).Prime ∧ p j ≠ 2) :
    ∀ i, minimal (Fin.castLE hr i) ≤ p i := by
  have step (i : Fin n) (h : i.val = 0 ∨ minimal ⟨i.val-1, by omega⟩ < p i) :
      minimal (Fin.castLE hr i) ≤ p i := by
    by_cases hb : p i < 30
    · exact next_prime (Fin.castLE hr i) ⟨p i, hb⟩ (hp i).1 (hp i).2 h
    · have hmax : ∀ j : Fin 9, minimal j < 30 := by decide +kernel
      exact (hmax _).le.trans (le_of_not_gt hb)
  rintro ⟨i, hi⟩
  induction i with
  | zero => exact step _ (Or.inl rfl)
  | succ i ih =>
    exact step _ (Or.inr ((ih (by omega)).trans_lt
      (hs (show (⟨i, by omega⟩ : Fin n) < ⟨i+1, hi⟩ from Fin.mk_lt_mk.mpr (by omega)))))

theorem reduce_minimal {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card ≤ 9) : Grid minimal := by
  obtain ⟨p, hs, hp, _, g⟩ := to_grid c rfl
  exact compress hr (by decide +kernel : ∀ j, 1 < minimal j) (dominates hr hs hp) g

/-- Se deja explícita la única exclusión pendiente para esta vía. -/
theorem rank_ten (exclude : ¬ Grid minimal)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    10 ≤ (Finset.univ.lcm m).primeFactors.card := by
  by_contra! h
  exact exclude (reduce_minimal c (by omega))

private lemma prime_in_prod {L : ℕ} {f : Fin L → ℕ} {p : ℕ} (hp : p.Prime)
    (s : Finset (Fin L)) (hd : p ∣ ∏ i ∈ s, f i) :
    ∃ i, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hd; exact False.elim (hp.not_dvd_one hd)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hd
    exact (hp.dvd_mul.mp hd).elim (fun h => ⟨i,h⟩) ih

private lemma congr_prod {n : ℕ} {f : Fin n → ℕ} {a b : ℕ}
    (hco : ∀ i j, i ≠ j → (f i).Coprime (f j)) (h : ∀ i, a ≡ b [MOD f i])
    (s : Finset (Fin n)) : a ≡ b [MOD ∏ i ∈ s, f i] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hc : (f i).Coprime (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right (fun j hj => hco i j (fun he => hi (he ▸ hj)))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h i,ih⟩

/-- La conversión inversa reconstruye los módulos, con los exponentes originales. -/
theorem to_cover_exact {n L : ℕ} {p : Fin n → ℕ} {d : Fin L → Fin n → ℕ}
    (hi : Function.Injective p) (hp : ∀ j, (p j).Prime ∧ p j ≠ 2) (g : IsGrid p d) :
    ∃ (a : Fin L → ℤ) (m : Fin L → ℕ), Cover a m ∧
      (Finset.univ.lcm m).primeFactors ⊆ Finset.univ.image p ∧
      ∀ k j, (m k).factorization (p j) = d k j := by
  obtain ⟨t, hd, hn, hc⟩ := g
  let f := fun k j => p j ^ d k j
  let m := fun k => ∏ j, f k j
  have hnz (k j) : f k j ≠ 0 := pow_ne_zero _ (hp j).1.ne_zero
  have hmz (k) : m k ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hnz k j)
  have hco (k i j) (hij : i ≠ j) : (f k i).Coprime (f k j) :=
    Nat.coprime_pow_primes _ _ (hp i).1 (hp j).1 (hi.ne hij)
  have he (k j) : (m k).factorization (p j) = d k j := by
    unfold m
    rw [Nat.factorization_prod_apply (fun i _ => hnz k i), Finset.sum_eq_single j]
    · simp [f, Nat.factorization_pow, (hp j).1.factorization]
    · intro i _ hij
      simp [f, Nat.factorization_pow, (hp i).1.factorization, hi.ne hij]
    · simp
  let z := fun k => Nat.chineseRemainderOfFinset (t k) (f k) Finset.univ
    (fun i _ => hnz k i) (fun i _ j _ => hco k i j)
  let a : Fin L → ℤ := fun k => (z k).val
  refine ⟨a,m,⟨?_,?_,?_,?_⟩,?_,he⟩
  · intro w
    let Q := Finset.univ.lcm m
    have hQ : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun k _ => hmz k)
    let u := (w % (Q : ℤ)).toNat
    have hu : w ≡ (u : ℤ) [ZMOD (Q : ℤ)] := by
      unfold u
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ))]
      simp [Int.ModEq]
    obtain ⟨k,hk⟩ := hc (fun _ => u)
    refine ⟨k, (hu.of_dvd (Int.natCast_dvd_natCast.mpr
      (Finset.dvd_lcm (f := m) (Finset.mem_univ k)))).trans ?_⟩
    exact Int.natCast_modEq_iff.mpr (congr_prod (hco k)
      (fun i => (hk i).trans ((z k).property i (Finset.mem_univ i)).symm) Finset.univ)
  · intro k
    refine Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hmz k, fun heq => hn k ?_⟩
    funext j
    rw [← he, heq]
    simp
  · intro k
    exact odd_prod (m := f k)
      (fun j => ((hp j).1.eq_two_or_odd'.resolve_left (hp j).2).pow) Finset.univ
  · intro k l hkl
    apply hd
    funext j
    rw [← he, ← he, hkl]
  · intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hm : Finset.univ.lcm m ∣ ∏ k, m k :=
      Finset.lcm_dvd (fun _ hk => Finset.dvd_prod_of_mem m hk)
    obtain ⟨k,hk⟩ := prime_in_prod (f := m) hrp Finset.univ
      ((Nat.dvd_of_mem_primeFactors hr).trans hm)
    obtain ⟨j,hj⟩ := prime_in_prod (f := f k) hrp Finset.univ hk
    have hrj : r ∣ p j := hrp.dvd_of_dvd_pow hj
    have hjr := ((Nat.dvd_prime (hp j).1).mp hrj).resolve_left hrp.ne_one
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hjr.symm⟩

theorem rank_ten_iff :
    (∀ {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}, Cover a m →
      10 ≤ (Finset.univ.lcm m).primeFactors.card) ↔ ¬ Grid minimal := by
  refine ⟨fun h g => ?_, fun e _ _ _ c => rank_ten e c⟩
  obtain ⟨L,d,g⟩ := g
  have hi : Function.Injective minimal := by
    show ∀ ⦃i j : Fin 9⦄, minimal i = minimal j → i = j
    decide +kernel
  have hp : ∀ j, (minimal j).Prime ∧ minimal j ≠ 2 := by decide +kernel
  obtain ⟨a,m,c,sub,_⟩ := to_cover_exact hi hp g
  have hb := (h c).trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  simp at hb

#print axioms OddCoverBridge.rank_ten_iff
#print axioms OddCoverBridge.compress_same
#print axioms OddCoverBridge.to_cover_exact
end OddCoverBridge
