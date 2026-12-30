import Multiplicity12
import Columns11

/-! Summing the private-residue bound over a prescribed list. -/
namespace OddCoverPrivate
open OddCoverFinal OddCoverBridge OddCoverForced Finset

variable {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}

theorem disjoint {i j : Fin L} (hne : i ≠ j) :
    Disjoint (privateSet a m i) (privateSet a m j) := by
  apply Finset.disjoint_left.mpr
  intro z hi hj
  exact hne ((mem_privateSet.mp hj).2 i (mem_privateSet.mp hi).1)

noncomputable def allPrivate (a : Fin L → ℤ) (m : Fin L → ℕ) (s : Finset ℕ) :
    Finset (Fin (univ.lcm m)) :=
  (univ.filter fun j => m j ∈ s).biUnion (privateSet a m)

theorem private_sum (hc : Cover a m) (hr : (univ.lcm m).primeFactors.card ≤ 9)
    (s : Finset ℕ) (hs : ∀ x ∈ s, Forced x) (hD : 6557114959770375 ∣ univ.lcm m) :
    s.card * 864 ≤ (allPrivate a m s).card := by
  let I := univ.filter (fun j => m j ∈ s)
  have hI : I.image m = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    · intro hx
      obtain ⟨j,hj⟩ := hs x hx hc hr
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hx⟩,hj⟩
  have hcard : I.card = s.card := hI ▸ (card_image_of_injective _ hc.2.2.2).symm
  have hdis : (I : Set (Fin L)).PairwiseDisjoint (privateSet a m) :=
    fun _ _ _ _ hne => disjoint hne
  change s.card * 864 ≤ (I.biUnion (privateSet a m)).card
  rw [card_biUnion hdis]
  calc
    _ = ∑ _j ∈ I, 864 := by simp [hcard]
    _ ≤ _ := sum_le_sum fun j hj => private_864 hc hr (hs _ (mem_filter.mp hj).2) hD

set_option maxRecDepth 6000 in
theorem private_23328 (hc : Cover a m) (hr : (univ.lcm m).primeFactors.card ≤ 9)
    (hf : ∀ x ∈ required, Forced x) (hD : 6557114959770375 ∣ univ.lcm m) :
    23328 ≤ (allPrivate a m required.toFinset).card := by
  have sz : required.toFinset.card = 27 := by decide +kernel
  have bound := private_sum hc hr required.toFinset
    (fun x hx => hf x (List.mem_toFinset.mp hx)) hD
  rw [sz] at bound
  exact bound

end OddCoverPrivate
#print axioms OddCoverPrivate.private_23328
