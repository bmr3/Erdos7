import Orbit19
import Count19
import Frontier19

/-! Combine the transport of the vertex with the column and row tests.
The new obligations use exactly the original rounded short sums. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

attribute [local irreducible] reps18 maps18 groups17

def Tests (T : ℕ → Places → Finset VertY) (B : Profile15 → ℕ → Places → ℕ) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y : VertY,
    ∀ q ∈ trimmed z.2 (x,y) (T z.1 (x,y)),
      (cache19 r z.1 q).eval (x,y) ≤ B r z.1 (x,y)

def Tables (T : ℕ → Places → Finset VertY) : Prop :=
  ∃ B : Profile15 → ℕ → Places → ℕ,
    Tests T B ∧
    ∀ g ∈ groups17, ∀ p : Places,
      let F := frame16 (g/560)
      rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
        rawPeak F 12 9 (firstPrice true mainW) p +
        (∑ r, lift19 B r (address18 g r) p) + tailBill F.active.card 12 9 1377820778 ≤
          ceilingCost g p

def Good (T : ℕ → Places → Finset VertY) :=
  ∀ g r p, CoversY (frame16 (g/560)) (terms g r) p (T g p)

theorem tests_iff {T : ℕ → Places → Finset VertY} (h : Good T)
    (B : Profile15 → ℕ → Places → ℕ) : Tests T B ↔ OrbitCaps19 B := by
  constructor
  · rintro ht r ⟨g,w⟩ hw x hx y q hq
    have hm : continuation18 g r (x,y) ≤ B r g (x,y) := by
      rw [trimmed_eq hw _ (h g r (x,y))]
      refine Finset.sup_le fun a ha => ?_
      rw [OddCoverAxes.rawShort_eq]
      exact ht r (g,w) hw x hx y a ha
    rw [on_plan19 hw] at hm
    have he := Finset.sup_le_iff.mp hm q hq
    simpa only [cache19,OddCoverAxes.rawShort_eq] using he
  · intro ht r z hz x hx y q hq
    exact ht r z hz x hx y q (by
      simp only [trimmed,mem_product,mem_univ,true_and] at hq
      simp [candidates19,hq.1])

theorem tables_iff {T : ℕ → Places → Finset VertY} (h : Good T) :
    CostCaps17 rates16 ↔ Tables T := by
  rw [orbit_cost19]
  unfold OrbitTables19 Tables
  exact exists_congr fun B => and_congr_left' (tests_iff h B).symm

def selection (g : ℕ) (p : Places) := retain g p.2

theorem combined19 : CostCaps17 rates16 ↔ Tables selection :=
  tables_iff retain_covers

/-- In the remaining cases one may take the maximal elements for
any of the geometric paths. No count for this stronger version is used. -/
def finer (g : ℕ) (p : Places) :=
  if (selectY g p.2).isSome then selection g p
  else frontierY (Relation.TransGen (geometry g p))

theorem fine_subset (g : ℕ) (p : Places) : finer g p ⊆ selection g p := by
  unfold finer
  split
  · exact Subset.rfl
  · next hn =>
    unfold selection retain
    cases he : selectY g p.2 with
    | none => exact subset_univ _
    | some j => simp [he] at hn

theorem fine19 : CostCaps17 rates16 ↔ Tables finer := by
  apply tables_iff
  intro g r p
  unfold finer
  split
  · exact retain_covers g r p
  · exact CoversY.of_closure (R:=geometry g p) (fun _ _ => geometry_sound r) Subset.rfl

/-- Cardinality of the indexed comparisons in Tests, before any
further sharing of common layer entries. -/
def total (T : ℕ → Places → Finset VertY) : ℕ :=
  ∑ r : Profile15, ((plans19 r).map fun z => ((leaders19 z.1).map fun x =>
    ∑ y : VertY, (trimmed z.2 (x,y) (T z.1 (x,y))).card).sum).sum

theorem selection_count : total selection = 53186676 := count19

theorem finer_count : total finer ≤ 53186676 := by
  rw [← selection_count]
  apply sum_le_sum
  intro r _
  have aux {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
      (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact Nat.add_le_add (h a) ih
  refine aux _ _ _ fun z => aux _ _ _ fun x => sum_le_sum fun y _ => card_le_card ?_
  intro q hq
  simp only [trimmed,mem_product,mem_univ,true_and] at hq ⊢
  exact ⟨hq.1,fine_subset _ _ hq.2⟩

end
end OddCoverRows19
#print axioms OddCoverRows19.combined19
#print axioms OddCoverRows19.fine19
#print axioms OddCoverRows19.finer_count
