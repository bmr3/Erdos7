import Free11
import Anchor11

namespace OddCoverLive
open OddCoverBridge Finset
open scoped Classical
noncomputable section
variable {L : ℕ}

def layout (a b : Fin L → ℕ) : Table L :=
  fun k => ![a k,b k,0,0,0,0,0,0,0]

/-- Only the targets at 3 and 5 enter this condition. The density caps
and nonnegative padding may depend on the free pair. -/
def Residual (d : Table L) (a b : Fin L → ℕ) : Prop :=
  Function.Injective d ∧ (∀ k, d k ≠ 0) ∧
    (∃ u v, free d (layout a b) u v) ∧
    ∀ u v, free d (layout a b) u v →
      ∀ C : Config, 1 ≤ price d C (weights d (layout a b) u v)

theorem residual_of_grid {d : Table L} (h : IsGrid minimal d) :
    ∃ a b, Residual d a b := by
  obtain ⟨t,hi,hn,hc⟩ := h
  let a := fun k => t k 0
  let b := fun k => t k 1
  refine ⟨a,b,hi,hn,?_,?_⟩
  · obtain ⟨u,v,hf⟩ := free_pair d (layout a b) hi hn
    exact ⟨u,v,fun k hk => hf k hk.1 hk.2⟩
  · intro u v hf C
    have he : free d t u v := hf
    have hw : weights d t u v = weights d (layout a b) u v := by
      funext k
      have h : Anchor d t u v k ↔ Anchor d (layout a b) u v k := Iff.rfl
      simp only [weights,h]
    rw [← hw]
    exact anchor_price hc C he

/-- From an odd distinct cover directly to a constraint on two-coordinate layouts. -/
theorem residual_of_cover {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (univ.lcm m).primeFactors.card ≤ 9) :
    ∃ n, ∃ d : Table n, ∃ a b, Residual d a b := by
  obtain ⟨n,d,h⟩ := reduce_minimal c hr
  exact ⟨n,d,residual_of_grid h⟩

/-- A sufficient, still open, strict estimate over the anchor. -/
def AnchorEstimate : Prop :=
  ∀ n (d : Table n) (a b : Fin n → ℕ), Function.Injective d → (∀ k, d k ≠ 0) →
    ∃ u v, free d (layout a b) u v ∧
      ∃ C : Config, price d C (weights d (layout a b) u v) < 1

theorem rank_from_anchor (h : AnchorEstimate)
    {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card := by
  by_contra! hsmall
  obtain ⟨n,d,a,b,hi,hn,_,hp⟩ := residual_of_cover c (by omega)
  obtain ⟨u,v,hf,C,hlt⟩ := h n d a b hi hn
  exact not_lt_of_ge (hp u v hf C) hlt

end
end OddCoverLive
#print axioms OddCoverLive.residual_of_cover
#print axioms OddCoverLive.rank_from_anchor
