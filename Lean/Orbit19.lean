import Fewer19
import TransportPeak19
import Compressed19

/-! Continuation maxima at vertex rows with identical mass vectors
and the same branch coincide. Move the vertex and all bound marks
together. The original low and high terms still use the original vertex. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
attribute [local irreducible] reps18 maps18 groups17

theorem reorder_continuation19 (g : ℕ) (T : Reorder (frame16 (g/560)))
    (hm : ∀ i c, mass g (T.rows i) (T.cols c) = mass g i c)
    (r : Profile15) (p : Places) :
    continuation18 g r p = continuation18 g r (T.v16 p) := by
  apply transport_peak19 T
  rintro u v ⟨i,c⟩ hz
  obtain ⟨hr,hc⟩ := weight_eq19 T p (i,c) hz
  rw [show T.grid (i,c) = (T.rows i,T.cols c) by rfl] at hr hc ⊢
  rw [scaled_eq,scaled_eq,hm]
  simp only [factor,hr,hc]

private lemma swap_val19 {α : Type} (f : Row → α) {x y : Row} (h : f x = f y) (i : Row) :
    f (Equiv.swap x y i) = f i := by
  by_cases hi : i = x
  · subst i
    rw [Equiv.swap_apply_left,h]
  by_cases hj : i = y
  · subst i
    rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem twins_peak19 {g : ℕ} {x y : Row} (h : twins19 g x y = true) (r : Profile15)
    (v : VertY) : continuation18 g r (x,v) = continuation18 g r (y,v) := by
  obtain ⟨hs,hm⟩ := (twins_iff19 ..).mp h
  have hb (i : Row) := swap_val19 branch hs i
  have hc (i : Row) (c : Col) : mass g (Equiv.swap x y i) c = mass g i c :=
    swap_val19 (fun j => mass g j c) (hm c) i
  let T : Reorder (frame16 (g/560)) :=
    { rows := Equiv.swap x y
      cols := Equiv.refl _
      blocks := Equiv.refl _
      side := hb
      active := by
        rintro ⟨i,c⟩
        exact (mass_cases g (Equiv.swap x y i) c).2.symm.trans
          ((congrArg (fun a => a ≠ 0) (hc i c)).to_iff.trans (mass_cases g i c).2)
      block := by
        rintro ⟨i,c⟩ _
        simp only [Frame.block,hb,Equiv.refl_apply] }
  have he : T.v16 (x,v) = (y,v) := by
    change (Equiv.swap x y x, v) = (y,v)
    rw [Equiv.swap_apply_left]
  exact (reorder_continuation19 g T hc r (x,v)).trans (congrArg _ he)

theorem normalize_eq19 (g : ℕ) (r : Profile15) (p : Places) :
    continuation18 g r p = continuation18 g r (normalize19 g p) :=
  twins_peak19 (leader_spec19 g p.1) r p.2

def OrbitCaps19 (B : Profile15 → ℕ → Places → ℕ) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y : VertY, ∀ q ∈ candidates19 z.2 (x,y),
    (cache19 r z.1 q).eval (x,y) ≤ B r z.1 (x,y)

def lift19 (B : Profile15 → ℕ → Places → ℕ) (r : Profile15) (g : ℕ) (p : Places) :=
  B r g (normalize19 g p)

theorem orbit_caps19 (B : Profile15 → ℕ → Places → ℕ) :
    OrbitCaps19 B ↔ LocalCaps19 (lift19 B) := by
  rw [local_iff19]
  constructor
  · intro h r j hj p
    rw [← plan_keys19,List.mem_toFinset] at hj
    obtain ⟨⟨g,w⟩,hw,hg⟩ := List.mem_map.mp hj
    change g = j at hg
    subst j
    rw [normalize_eq19 g r p,on_plan19 hw]
    refine Finset.sup_le fun q hq => ?_
    rw [OddCoverAxes.rawShort_eq]
    exact h r (g,w) hw _ (leader_mem19 g p.1) p.2 q hq
  · intro h r z hz x hx y q hq
    have hh := (local_iff19 (lift19 B)).mpr h r z hz (x,y) q hq
    simpa only [OddCoverAxes.rawShort_eq,lift19,normalize19,leader_fixed19 hx,cache19] using hh

def OrbitTables19 : Prop :=
  ∃ B : Profile15 → ℕ → Places → ℕ,
    OrbitCaps19 B ∧
    ∀ g ∈ groups17, ∀ p : Places,
      let F := frame16 (g/560)
      rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
        rawPeak F 12 9 (firstPrice true mainW) p +
        (∑ r, lift19 B r (address18 g r) p) + tailBill F.active.card 12 9 1377820778 ≤
          ceilingCost g p

theorem orbit_tables19 : TableCaps19 ↔ OrbitTables19 := by
  constructor
  · rintro ⟨B,hb,ht⟩
    let A := fun r j p => continuation18 j r p
    have he : lift19 A = A := by
      funext r j p
      exact (normalize_eq19 j r p).symm
    refine ⟨A,(orbit_caps19 _).mpr ?_,?_⟩
    · rw [he,local_iff19]
      exact fun _ _ _ _ => le_rfl
    · intro g hg p
      rw [he]
      refine le_trans ?_ (ht g hg p)
      exact Nat.add_le_add (Nat.add_le_add le_rfl (sum_le_sum fun r _ =>
        (local_iff19 B).mp hb r _ (address18_mem hg r) p)) le_rfl
  · rintro ⟨B,hb,ht⟩
    exact ⟨lift19 B,(orbit_caps19 B).mp hb,ht⟩

theorem orbit_cost19 : CostCaps17 rates16 ↔ OrbitTables19 :=
  cost_iff19.trans orbit_tables19

end
end OddCoverRows18
#print axioms OddCoverRows18.reorder_continuation19
#print axioms OddCoverRows18.twins_peak19
#print axioms OddCoverRows18.orbit_caps19
#print axioms OddCoverRows18.orbit_cost19
