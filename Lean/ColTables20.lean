import ColOrbit20
import Combined19

/-! Apply the joint column and block normalization to any valid rule
for restricting the outer marks. Only the representative vertex needs
to use that rule. The other vertices inherit its continuation bound. -/
namespace OddCoverCols20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes
  OddCoverRows18 OddCoverRows19
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
attribute [local irreducible] reps18 maps18 groups17

def Tests (T : ℕ → Places → Finset VertY) (B : Profile15 → ℕ → Places → ℕ) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y ∈ ys z.1,
    ∀ q ∈ trimmed z.2 (x,y) (T z.1 (x,y)),
      (cache19 r z.1 q).eval (x,y) ≤ B r z.1 (x,y)

def restore (B : Profile15 → ℕ → Places → ℕ) (r : Profile15) (g : ℕ) (p : Places) :=
  B r g (normalize g p)

theorem tests_iff {T : ℕ → Places → Finset VertY} (h : Good T)
    (B : Profile15 → ℕ → Places → ℕ) : Tests T B ↔ LocalCaps19 (restore B) := by
  rw [local_iff19]
  constructor
  · intro ht r j hj p
    rw [← plan_keys19,List.mem_toFinset] at hj
    obtain ⟨⟨g,w⟩,hw,hg⟩ := List.mem_map.mp hj
    change g = j at hg
    subst j
    rw [peak_eq g r p,trimmed_eq hw _ (h g r (normalize g p))]
    refine Finset.sup_le fun q hq => ?_
    rw [OddCoverAxes.rawShort_eq]
    exact ht r (g,w) hw _ (leader_mem19 g p.1) _ (repY_mem g p.2) q hq
  · intro ht r z hz x hx y hy q hq
    have hxq : q ∈ candidates19 z.2 (x,y) := by
      simp only [trimmed,mem_product,mem_univ,true_and] at hq
      simp [candidates19,hq.1]
    have hh := (local_iff19 (restore B)).mpr ht r z hz (x,y) q hxq
    simpa only [OddCoverAxes.rawShort_eq,restore,normalize,leader_fixed19 hx,
      repY_fixed hy,cache19] using hh

def Tables (T : ℕ → Places → Finset VertY) : Prop :=
  ∃ B : Profile15 → ℕ → Places → ℕ,
    Tests T B ∧
    ∀ g ∈ groups17, ∀ p : Places,
      let F := frame16 (g/560)
      rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
        rawPeak F 12 9 (firstPrice true mainW) p +
        (∑ r, restore B r (address18 g r) p) + tailBill F.active.card 12 9 1377820778 ≤
          ceilingCost g p

theorem tables_iff {T : ℕ → Places → Finset VertY} (h : Good T) :
    CostCaps17 rates16 ↔ Tables T := by
  rw [cost_iff19]
  constructor
  · rintro ⟨B,hb,ht⟩
    let A := fun r j p => continuation18 j r p
    have he : restore A = A := by
      funext r j p
      exact (peak_eq j r p).symm
    refine ⟨A,(tests_iff h _).mpr ?_,?_⟩
    · rw [he,local_iff19]
      exact fun _ _ _ _ => le_rfl
    · intro g hg p
      rw [he]
      refine le_trans ?_ (ht g hg p)
      exact Nat.add_le_add (Nat.add_le_add le_rfl (sum_le_sum fun r _ =>
        (local_iff19 B).mp hb r _ (address18_mem hg r) p)) le_rfl
  · rintro ⟨B,hb,ht⟩
    exact ⟨restore B,(tests_iff h B).mp hb,ht⟩

theorem selection_iff : CostCaps17 rates16 ↔ Tables selection :=
  tables_iff retain_covers

def total (T : ℕ → Places → Finset VertY) : ℕ :=
  ∑ r : Profile15, ((plans19 r).map fun z => ((leaders19 z.1).map fun x =>
    ((ys z.1).map fun y => (trimmed z.2 (x,y) (T z.1 (x,y))).card).sum).sum).sum

end
end OddCoverCols20
#print axioms OddCoverCols20.tests_iff
#print axioms OddCoverCols20.tables_iff
#print axioms OddCoverCols20.selection_iff
