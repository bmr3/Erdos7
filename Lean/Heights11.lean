import Supports11

namespace OddCoverBridge

/-- Excluir profundidad menor que la indicada en una coordenada del perfil mínimo. -/
def HeightExclusion (i : Fin 9) (b : ℕ) : Prop :=
  ∀ {L : ℕ} {d : Fin L → Fin 9 → ℕ}, IsGrid minimal d → (∀ k, d k i < b) → False

theorem height_bound {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    {p : Fin 9 → ℕ} (g : IsGrid minimal (fun k j => (m k).factorization (p j)))
    {i : Fin 9} {b : ℕ} (e : HeightExclusion i b) :
    b ≤ (Finset.univ.lcm m).factorization (p i) := by
  by_contra! h
  apply e g
  intro k
  have hm (l) : m l ≠ 0 := (Nat.zero_lt_of_lt (c.2.1 l)).ne'
  have hQ : Finset.univ.lcm m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun l _ => hm l)
  exact (((Nat.factorization_le_iff_dvd (hm k) hQ).mpr
    (Finset.dvd_lcm (f := m) (Finset.mem_univ k))) (p i)).trans_lt h

def divisor (q : ℕ) := 3^5 * 5^3 * 7^2 * 11^2 * 13^2 * 17 * 19 * 23 * q

private theorem combine {q Q : ℕ}
    (hq : q = 29 ∨ q = 31 ∨ q = 37)
    (h3 : 3^5 ∣ Q) (h5 : 5^3 ∣ Q) (h7 : 7^2 ∣ Q) (h11 : 11^2 ∣ Q)
    (h13 : 13^2 ∣ Q) (h17 : 17 ∣ Q) (h19 : 19 ∣ Q) (h23 : 23 ∣ Q) (hl : q ∣ Q) :
    divisor q ∣ Q := by
  have mul {r s : ℕ} (hr : r ∣ Q) (hs : s ∣ Q) (h : Nat.Coprime r s) : r*s ∣ Q :=
    h.mul_dvd_of_dvd_of_dvd hr hs
  have a := mul h3 h5 (by decide +kernel)
  have b := mul a h7 (by decide +kernel)
  have c := mul b h11 (by decide +kernel)
  have d := mul c h13 (by decide +kernel)
  have e := mul d h17 (by decide +kernel)
  have f := mul e h19 (by decide +kernel)
  have g := mul f h23 (by decide +kernel)
  exact mul g hl (by rcases hq with rfl|rfl|rfl <;> decide +kernel)

/-- Los dos perfiles frontera y las cinco exclusiones de alturas quedan como premisas. -/
theorem support_and_divisor
    (eA : ¬ Grid (model 23 41)) (eB : ¬ Grid (model 29 31))
    (e3 : HeightExclusion 0 5) (e5 : HeightExclusion 1 3)
    (e7 : HeightExclusion 2 2) (e11 : HeightExclusion 3 2) (e13 : HeightExclusion 4 2)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card ≤ 9) :
    ∃ q, (q = 29 ∨ q = 31 ∨ q = 37) ∧
      Set.range (model 23 q) = ↑(Finset.univ.lcm m).primeFactors ∧
      divisor q ∣ Finset.univ.lcm m ∧ 6557114959770375 ≤ Finset.univ.lcm m := by
  obtain ⟨q,hq,hQ,_,g⟩ := three_profiles eA eB c hr
  let Q := Finset.univ.lcm m
  have hQ0 : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr
    (fun k _ => (Nat.zero_lt_of_lt (c.2.1 k)).ne')
  have hd (j) : model 23 q j ∣ Q := by
    apply Nat.dvd_of_mem_primeFactors
    change model 23 q j ∈ (↑(Finset.univ.lcm m).primeFactors : Set ℕ)
    rw [← hQ]
    exact ⟨j,rfl⟩
  have h3 : 5 ≤ Q.factorization 3 := height_bound c (p := model 23 q) g e3
  have h5 : 3 ≤ Q.factorization 5 := height_bound c (p := model 23 q) g e5
  have h7 : 2 ≤ Q.factorization 7 := height_bound c (p := model 23 q) g e7
  have h11 : 2 ≤ Q.factorization 11 := height_bound c (p := model 23 q) g e11
  have h13 : 2 ≤ Q.factorization 13 := height_bound c (p := model 23 q) g e13
  have dvd := combine hq ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hQ0).mpr h3)
    ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hQ0).mpr h5)
    ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hQ0).mpr h7)
    ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hQ0).mpr h11)
    ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hQ0).mpr h13) (hd 5) (hd 6) (hd 7) (hd 8)
  refine ⟨q,hq,hQ,dvd, ?_⟩
  have low : 6557114959770375 ≤ divisor q := by
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  exact low.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0) dvd)

#print axioms OddCoverBridge.support_and_divisor
end OddCoverBridge
