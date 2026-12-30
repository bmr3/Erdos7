import Heights11

namespace OddCoverBridge

private theorem exclude_by_dominance {p q : Fin 9 → ℕ}
    (hp : ∀ j, 1 < p j) (hle : ∀ j, p j ≤ q j) (e : ¬ Grid p) : ¬ Grid q :=
  fun g => e (compress (le_refl 9) hp hle g)

theorem exclude41 (e37 : ¬ Grid (model 23 37)) : ¬ Grid (model 23 41) :=
  exclude_by_dominance (p := model 23 37) (by decide +kernel) (by decide +kernel) e37

theorem exclude37 (e31 : ¬ Grid (model 23 31)) : ¬ Grid (model 23 37) :=
  exclude_by_dominance (p := model 23 31) (by decide +kernel) (by decide +kernel) e31

theorem excludePair (e31 : ¬ Grid (model 23 31)) : ¬ Grid (model 29 31) :=
  exclude_by_dominance (p := model 23 31) (by decide +kernel) (by decide +kernel) e31

theorem two_profiles (e37 : ¬ Grid (model 23 37)) (eB : ¬ Grid (model 29 31))
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card ≤ 9) :
    ∃ q : ℕ, (q = 29 ∨ q = 31) ∧
      Set.range (model 23 q) = ↑(Finset.univ.lcm m).primeFactors ∧
      IsGrid (model 23 q) (fun k j => (m k).factorization (model 23 q j)) ∧
      IsGrid minimal (fun k j => (m k).factorization (model 23 q j)) := by
  obtain ⟨q,hq,hQ,g,hmin⟩ := three_profiles (exclude41 e37) eB c hr
  have he : q ≠ 37 := by
    rintro rfl
    exact e37 ⟨L,_,g⟩
  exact ⟨q,by omega,hQ,g,hmin⟩

/-- Basta excluir (23,31) para que cualquier cobertura de rango a lo sumo nueve
tenga exactamente los primeros nueve primos impares como soporte. -/
theorem one_profile (e31 : ¬ Grid (model 23 31))
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card ≤ 9) :
    Set.range minimal = ↑(Finset.univ.lcm m).primeFactors ∧
      IsGrid minimal (fun k j => (m k).factorization (minimal j)) := by
  obtain ⟨q,hq,hQ,g,_⟩ := two_profiles (exclude37 e31) (excludePair e31) c hr
  rcases hq with rfl|rfl
  · exact ⟨hQ,g⟩
  · exact (e31 ⟨L,_,g⟩).elim

theorem two_profiles_and_divisor
    (e37 : ¬ Grid (model 23 37)) (eB : ¬ Grid (model 29 31))
    (e3 : HeightExclusion 0 5) (e5 : HeightExclusion 1 3)
    (e7 : HeightExclusion 2 2) (e11 : HeightExclusion 3 2) (e13 : HeightExclusion 4 2)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (Finset.univ.lcm m).primeFactors.card ≤ 9) :
    ∃ q, (q = 29 ∨ q = 31) ∧
      Set.range (model 23 q) = ↑(Finset.univ.lcm m).primeFactors ∧
      divisor q ∣ Finset.univ.lcm m ∧ 6557114959770375 ≤ Finset.univ.lcm m := by
  obtain ⟨q,hq,hQ,hd,hb⟩ := support_and_divisor (exclude41 e37) eB e3 e5 e7 e11 e13 c hr
  obtain ⟨r,hr,hrQ,_,_⟩ := two_profiles e37 eB c hr
  have hqr : q ∈ Set.range (model 23 r) := by
    rw [hrQ,← hQ]
    exact ⟨8,rfl⟩
  obtain ⟨i,hi⟩ := hqr
  have small : model 23 r i ≤ 31 := by
    rcases hr with rfl|rfl
    · exact (by decide +kernel : ∀ j, model 23 29 j ≤ 31) i
    · exact (by decide +kernel : ∀ j, model 23 31 j ≤ 31) i
  exact ⟨q,by omega,hQ,hd,hb⟩

#print axioms OddCoverBridge.two_profiles
#print axioms OddCoverBridge.one_profile
#print axioms OddCoverBridge.two_profiles_and_divisor
end OddCoverBridge
