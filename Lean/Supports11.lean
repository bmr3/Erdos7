import Bridge11

namespace OddCoverBridge
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

private theorem increase_last {n : ℕ} {p : Fin n → ℕ} (hr : n ≤ 9)
    (hd : ∀ i, minimal (Fin.castLE hr i) ≤ p i)
    (h8 : ∀ i : Fin n, i.val = 8 → 41 ≤ p i) (g : Grid p) : Grid (model 23 41) := by
  apply compress hr (by decide +kernel : ∀ j, 1 < model 23 41 j) _ g
  intro i
  have key : ∀ j : Fin 9,
      model 23 41 j ≤ minimal j ∨ (j.val = 8 ∧ model 23 41 j = 41) := by decide +kernel
  rcases key (Fin.castLE hr i) with h | ⟨hj, h⟩
  · exact h.trans (hd i)
  · exact h.le.trans (h8 i hj)

theorem rank_nine (exclude : ¬ Grid (model 23 41))
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    9 ≤ (Finset.univ.lcm m).primeFactors.card := by
  by_contra! h
  obtain ⟨p, hs, hp, _, g⟩ := to_grid c rfl
  exact exclude (increase_last h.le (dominates h.le hs hp) (by intro i hi; omega) g)

private theorem increase_pair {p : Fin 9 → ℕ}
    (hd : ∀ i, minimal i ≤ p i)
    (h7 : 29 ≤ p 7) (h8 : 31 ≤ p 8) (g : Grid p) : Grid (model 29 31) := by
  apply compress (le_refl 9) (by decide +kernel : ∀ j, 1 < model 29 31 j) _ g
  intro i
  have key : ∀ j : Fin 9, model 29 31 j ≤ minimal j ∨ j = 7 ∨ j = 8 := by decide +kernel
  rcases key i with h | rfl | rfl
  · exact h.trans (hd i)
  · exact h7
  · exact h8

private theorem prev_prime :
    ∀ i : Fin 7, ∀ p : Fin 24, p.val.Prime →
      minimal ⟨i.val,by omega⟩ ≤ p.val → p.val < minimal ⟨i.val+1,by omega⟩ →
      p.val = minimal ⟨i.val,by omega⟩ := by decide +kernel

private theorem fix_first_eight {p : Fin 9 → ℕ} (hs : StrictMono p)
    (hp : ∀ j, (p j).Prime ∧ p j ≠ 2)
    (hd : ∀ i, minimal i ≤ p i) (h7 : p 7 = 23) : p = model 23 (p 8) := by
  have step (k : ℕ) : ∀ i : Fin 9, i.val + k = 7 → p i = minimal i := by
    induction k with
    | zero =>
      intro i hi
      have he : i = 7 := by omega
      subst i
      exact h7
    | succ k ih =>
      intro i hi
      let j : Fin 9 := ⟨i.val+1,by omega⟩
      have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
      have ht := (hs hij).trans_eq (ih j (by simp [j];omega))
      have hi7 : i < 7 := by omega
      have hb : p i < 24 := by have := hs hi7; omega
      exact prev_prime ⟨i.val, by omega⟩ ⟨p i,hb⟩ (hp i).1 (hd i) ht
  funext i
  by_cases hi : i.val < 8
  · have eq : ∀ t : ℕ, ∀ i : Fin 9, model 23 t i = if i.val = 8 then t else minimal i := by
      intro t j
      fin_cases j <;> rfl
    rw [eq, if_neg (Nat.ne_of_lt hi)]
    exact step (7-i.val) i (by omega)
  · have he : i = 8 := by omega
    subst i
    rfl

/-- Dicotomía incondicional. Entrada y salida son sistemas de cajas con profundidad libre. -/
theorem grid_cases {p : Fin 9 → ℕ} (hs : StrictMono p)
    (hp : ∀ j, (p j).Prime ∧ p j ≠ 2) (g : Grid p) :
    Grid (model 23 41) ∨ Grid (model 29 31) ∨
      ∃ q : ℕ, (q = 29 ∨ q = 31 ∨ q = 37) ∧ p = model 23 q := by
  have hd : ∀ i, minimal i ≤ p i := dominates (le_refl 9) hs hp
  have hp7 := (hp 7).1
  have hp8 := (hp 8).1
  have h78 : p 7 < p 8 := hs (by decide)
  have h7 : 23 ≤ p 7 := hd 7
  have h8 : 29 ≤ p 8 := hd 8
  by_cases h : 41 ≤ p 8
  · left
    apply increase_last (le_refl 9) hd _ g
    intro i hi
    have hi8 : i = 8 := by omega
    exact hi8.symm ▸ h
  have lt : p 8 < 41 := by omega
  have sieve (x : ℕ) (pr : x.Prime) (l : 23 ≤ x) : x%2 ≠ 0 ∧ x%3 ≠ 0 ∧ x%5 ≠ 0 := by
    have aux (k : ℕ) (h : 1 < k) (h' : k < x) : x%k ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero hz) with he|he <;> omega
    exact ⟨aux 2 (by decide) (by omega), aux 3 (by decide) (by omega), aux 5 (by decide) (by omega)⟩
  have table : ∀ u : Fin 41, (u.val%2 ≠ 0 ∧ u.val%3 ≠ 0 ∧ u.val%5 ≠ 0) → 23 ≤ u.val →
      u.val = 23 ∨ u.val = 29 ∨ u.val = 31 ∨ u.val = 37 := by decide +kernel
  have t7 : p 7 = 23 ∨ p 7 = 29 ∨ p 7 = 31 ∨ p 7 = 37 :=
    table ⟨p 7, by omega⟩ (sieve _ hp7 h7) h7
  have t8 : p 8 = 23 ∨ p 8 = 29 ∨ p 8 = 31 ∨ p 8 = 37 :=
    table ⟨p 8, lt⟩ (sieve _ hp8 (show 23 ≤ p 8 by omega)) (show 23 ≤ p 8 by omega)
  by_cases he : p 7 = 23
  · exact Or.inr (Or.inr ⟨p 8, by omega, fix_first_eight hs hp hd he⟩)
  · exact Or.inr (Or.inl (increase_pair hd (by omega) (by omega) g))

/-- Los dos casos frontera bastan para forzar los tres soportes candidatos.
Se conservan además las profundidades exactas de todos los módulos. -/
theorem three_profiles (eA : ¬ Grid (model 23 41)) (eB : ¬ Grid (model 29 31))
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card ≤ 9) :
    ∃ q : ℕ, (q = 29 ∨ q = 31 ∨ q = 37) ∧
      Set.range (model 23 q) = ↑(Finset.univ.lcm m).primeFactors ∧
      IsGrid (model 23 q) (fun k j => (m k).factorization (model 23 q j)) ∧
      IsGrid minimal (fun k j => (m k).factorization (model 23 q j)) := by
  have he := le_antisymm hr (rank_nine eA c)
  obtain ⟨p, hs, hp, hQ, g⟩ := to_grid_exact c he
  have hmin : IsGrid minimal (fun k j => (m k).factorization (p j)) :=
    compress_same (by decide +kernel : ∀ j, 1 < minimal j)
      (dominates (le_refl 9) hs hp) g
  rcases grid_cases hs hp ⟨L,_,g⟩ with h | h | ⟨q,hq,rfl⟩
  · exact (eA h).elim
  · exact (eB h).elim
  · exact ⟨q,hq,hQ,g,hmin⟩

#print axioms OddCoverBridge.three_profiles
#print axioms OddCoverBridge.grid_cases
end OddCoverBridge
