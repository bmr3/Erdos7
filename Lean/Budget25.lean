import Pay25

/-! Bounds for the infimum over a normalization fiber. The budget need
not be constant on the fiber. For the original point no fixed-point
hypothesis on the normalization is needed. -/
namespace OddCoverReplay25
open OddCoverReplay24 OddCoverSymmetry25 OddCoverShape OddCoverGroups
open OddCoverRows18 OddCoverInteger Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price OddCoverSum21.select

def address (p : Places) := 28*p.1.val + 7*p.2.1.val + p.2.2.val

theorem address_lt (p : Places) : address p < 140 := by unfold address; omega
theorem decode_address (p : Places) : decodeV16 (address p) = p := by
  obtain ⟨i,c,t⟩ := p
  simp only [address,decodeV16,Prod.mk.injEq,Fin.ext_iff]
  omega

def budgetAt (t g : ℕ) (N : Places → Places) (p : Places) :=
  univ.inf' (univ_nonempty : (univ : Finset Places).Nonempty) fun r =>
    allowance t g (address (if N r = p then r else p))

def Normalizes (g : ℕ) (N : Places → Places) : Prop :=
  ∀ r, ∃ T : Action g, T.move r = N r

theorem budget_bound (hi : InitialBills) {t g : ℕ} (hr : required t g)
    {N : Places → Places} (hN : Normalizes g N) (p : Places) :
    common g (curve t) p ≤ budgetAt t g N p := by
  have hall (r : Places) : common g (curve t) r ≤ allowance t g (address r) := by
    have hh := hi t g hr (address r) (address_lt r)
    rwa [decode_address] at hh
  unfold budgetAt
  apply Finset.le_inf'
  intro r _
  split
  · next h =>
    obtain ⟨T,hT⟩ := hN r
    have he := T.common_eq (curve t) r
    rw [hT,h] at he
    rw [← he]
    exact hall r
  · exact hall p

theorem restored (hi : InitialBills) {t g : ℕ} (hr : required t g)
    {N : Places → Places} (hN : Normalizes g N) (p : Places) :
    common g (curve t) p ≤ budgetAt t g N (N p) ∧
    budgetAt t g N (N p) ≤ allowance t g (address p) := by
  constructor
  · obtain ⟨T,hT⟩ := hN p
    rw [T.common_eq (curve t) p,hT]
    exact budget_bound hi hr hN (N p)
  · let f := fun r => allowance t g (address (if N r = N p then r else N p))
    have hm := Finset.inf'_le f (mem_univ p)
    exact hm.trans (by simp [f])
end
end OddCoverReplay25
#print axioms OddCoverReplay25.restored
