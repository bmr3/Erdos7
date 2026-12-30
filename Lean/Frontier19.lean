import Projection19

/-! Retain maximal column/block pairs, breaking mutual dominance by their
position in column-major order. A certified step need only dominate its
source. The closure also dominates, so chains may be composed before the
maximal pairs are selected. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger OddCoverCoarse
open scoped Classical
noncomputable section

variable {F : Frame} {P : Price} {t : Places} {T : Finset VertY}
variable {R : VertY → VertY → Prop} {x y z : VertY}

theorem H.refl (F : Frame) (P : Price) (t : Places) (y : VertY) : H F P t y y :=
  ⟨fun _ _ _ _ _ _ => le_rfl,
   fun k => ⟨k, fun _ _ _ _ _ _ _ => le_rfl⟩,
   fun c => ⟨c, fun _ _ _ _ _ _ _ => le_rfl⟩⟩

theorem H.trans (hxy : H F P t x y) (hyz : H F P t y z) : H F P t x z := by
  refine ⟨fun u hu v hv b i =>
    (hxy.1 u hu v hv b i).trans (hyz.1 u hu v hv b i), ?_, ?_⟩
  · intro k
    obtain ⟨j,hj⟩ := hxy.2.1 k
    obtain ⟨l,hl⟩ := hyz.2.1 j
    exact ⟨l,fun u hu v hv hp b i =>
      (hj u hu v hv hp b i).trans (hl u hu v hv hp b i)⟩
  · intro c
    obtain ⟨j,hj⟩ := hxy.2.2 c
    obtain ⟨l,hl⟩ := hyz.2.2 j
    exact ⟨l,fun u hu v hv hp b i =>
      (hj u hu v hv hp b i).trans (hl u hu v hv hp b i)⟩

def rankY (y : VertY) : ℕ := y.1.val * 7 + y.2.val

def improvesY (R : VertY → VertY → Prop) (y z : VertY) :=
  R y z ∧ (¬ R z y ∨ rankY z < rankY y)

def frontierY (R : VertY → VertY → Prop) : Finset VertY :=
  univ.filter fun y => ¬ ∃ z, improvesY R y z

theorem improvesY.irrefl (R : VertY → VertY → Prop) (y : VertY) : ¬ improvesY R y y := by
  rintro ⟨h,hn | lt⟩
  · exact hn h
  · exact Nat.lt_irrefl _ lt

theorem improvesY.trans (hxy : improvesY R x y) (hyz : improvesY R y z)
    (htr : ∀ ⦃a b c⦄, R a b → R b c → R a c) : improvesY R x z := by
  refine ⟨htr hxy.1 hyz.1, ?_⟩
  by_cases hzx : R z x
  · exact Or.inr (Nat.lt_trans
      (hyz.2.resolve_left (not_not.mpr (htr hzx hxy.1)))
      (hxy.2.resolve_left (not_not.mpr (htr hyz.1 hzx))))
  exact Or.inl hzx

/-- Every discarded pair has a strictly better representative among the
retained pairs. Minimize the number of strict successors to find one. -/
theorem frontierY_spec (htr : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (hy : y ∉ frontierY R) : ∃ z ∈ frontierY R, improvesY R y z := by
  let S := fun a => univ.filter fun b => improvesY R a b
  have hs : (S y).Nonempty := by
    by_contra hn
    apply hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨z,hz⟩
    exact hn ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image (S y) (fun a => (S a).card) hs
  have hyz := (mem_filter.mp hz).2
  refine ⟨z,mem_filter.mpr ⟨mem_univ _, ?_⟩,hyz⟩
  rintro ⟨w,hzw⟩
  have hss : S w ⊂ S z := by
    refine ⟨?_,?_⟩
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,hzw.trans (mem_filter.mp ha).2 htr⟩
    · intro hh
      have hw : w ∈ S w := hh (mem_filter.mpr ⟨mem_univ _,hzw⟩)
      exact improvesY.irrefl R w (mem_filter.mp hw).2
  exact Nat.not_lt_of_ge (hmin w (mem_filter.mpr ⟨mem_univ _,hyz.trans hzw htr⟩))
    (card_lt_card hss)

theorem CoversY.of_frontier (hs : ∀ ⦃y z⦄, R y z → H F P t y z)
    (htr : ∀ ⦃x y z⦄, R x y → R y z → R x z) (ht : frontierY R ⊆ T) :
    CoversY F P t T := by
  intro y hy
  obtain ⟨z,hz,hyz⟩ := frontierY_spec htr (fun h => hy (ht h))
  exact ⟨z,ht hz,hs hyz.1⟩

theorem CoversY.of_closure (hs : ∀ ⦃y z⦄, R y z → H F P t y z)
    (ht : frontierY (Relation.TransGen R) ⊆ T) : CoversY F P t T := by
  refine CoversY.of_frontier ?_ (fun _ _ _ => Relation.TransGen.trans) ht
  intro y z h
  induction h with
  | single h => exact hs h
  | tail _ h ih => exact ih.trans (hs h)

/-- Alternative certificate. Give one strictly descending step per discarded
pair. No transitivity or completeness check on an external matrix is needed. -/
theorem CoversY.of_descent (cost : VertY → ℕ)
    (hs : ∀ y, y ∉ T → ∃ z, H F P t y z ∧ cost z < cost y) : CoversY F P t T := by
  intro y
  induction y using WellFounded.induction (measure cost).wf with
  | h y ih =>
    intro hy
    obtain ⟨z,hyz,hlt⟩ := hs y hy
    by_cases hz : z ∈ T
    · exact ⟨z,hz,hyz⟩
    obtain ⟨w,hw,hzw⟩ := ih z hlt hz
    exact ⟨w,hw,hyz.trans hzw⟩

end

/-- Only the selected edges are checked. The relation test may be incomplete. -/
def checkY (r : VertY → VertY → Bool) (T : Finset VertY)
    (next : VertY → VertY) (cost : VertY → ℕ) : Bool :=
  decide (∀ y : VertY, y ∈ T ∨ (r y (next y) = true ∧ cost (next y) < cost y))

theorem CoversY.of_check {F : Frame} {P : Price} {t : Places} {T : Finset VertY}
    {r : VertY → VertY → Bool} {next : VertY → VertY} {cost : VertY → ℕ}
    (hs : ∀ ⦃y z⦄, r y z = true → H F P t y z)
    (hc : checkY r T next cost = true) : CoversY F P t T := by
  apply CoversY.of_descent cost
  intro y hy
  unfold checkY at hc
  obtain ⟨he,hl⟩ := (of_decide_eq_true hc y).resolve_left hy
  exact ⟨next y,hs he,hl⟩

end OddCoverRows19
#print axioms OddCoverRows19.CoversY.of_frontier
#print axioms OddCoverRows19.CoversY.of_closure
#print axioms OddCoverRows19.CoversY.of_check
