import Gate16
import SummarySets16

/-! Translate two forms of interval records to the real primary condition.
The upper comparison is an explicit remaining arithmetic obligation.
Each existential is outside the quantifier over the 140 residual vertices. -/
namespace OddCoverSummary
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

def InitialBound (F : Frame) (v : Places) (j : Quad) (u : ℕ) :=
  ∃ (W : Rule) (A : PriceArrays) (M : ℕ),
    (∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0) ∧
    (∀ z ∈ F.active, W.mass z = 1) ∧
    GoodArrays F W A 1000000000 ∧ ArrayCaps F A M ∧
    ∀ t, 120000 * fastBlend v t (baseCostN F A M j) ≤ u * fastBlend v t (reserveN F)

def LaterBound (F : Frame) (v : Places) (j : Quad) (u b : ℕ) :=
  ∀ D : Site F, (D.row,D.col,D.bl) = v →
    ∃ (W : Rule) (w : Grid → ℕ) (A : PriceArrays) (M : ℕ),
    Weighs F W w ∧ (∀ l, Observes F W j l) ∧
    GoodArrays F W A 1000000000 ∧ ArrayCaps F A M ∧
    ∀ r, b ≤ reserve D 0 w r ∧
      120000 * billN D 0 12 9 (vertexCode r) A M j none ≤ u * reserve D 0 w r

def UpperRow (tag x : ℕ) : Prop :=
  let k := idx x
  let F := frame16 k.1
  let v := decodeV16 k.2.2
  let j := decodeQ16 k.2.1
  if tag = 0 then InitialBound F v j (ceiling x)
  else LaterBound F v j (ceiling x) (fund x)

lemma initial_key {F : Frame} {v : Places} {j : Quad} {u : ℕ}
    (h : InitialBound F v j u) (hu : u ≤ 999999980) :
    PrimaryKey15 F v j := by
  obtain ⟨W,A,M,hw,hm,ha,hc,hb⟩ := h
  apply primary_of_gate hw hm ha hc
  intro t
  rw [fastCheck,decide_eq_true_eq]
  have hh := (hb t).trans (Nat.mul_le_mul_right _ hu)
  omega

lemma later_key {F : Frame} {v : Places} {j : Quad} {u b : ℕ}
    (h : LaterBound F v j u b) (hu : u ≤ 999999980) (hb : 800000 ≤ b) :
    PrimaryKey15 F v j := by
  right
  intro D hd l
  obtain ⟨W,w,A,M,hw,hs,ha,hc,ht⟩ := h D hd
  apply paid_of_gate D 0 j l none (Or.inr rfl) hw (hs l) ha hc
  exact fun r => ⟨hb.trans (ht r).1,(ht r).2.trans (Nat.mul_le_mul_right _ hu)⟩

theorem regime_of_rows {tag n lo hi : ℕ} {ws : List ℕ} {keys : Finset Id16}
    (hv : Valid tag n lo hi ws) (hs : addresses ws = keys)
    (h : ∀ x ∈ ws, UpperRow tag x) : Regime16 keys := by
  intro k hk
  rw [← hs] at hk
  obtain ⟨x,hx,rfl⟩ := address_mem.mp hk
  obtain ⟨hu,hb,_⟩ := hv.info hx
  have ha := h x hx
  simp only [UpperRow] at ha
  split at ha
  · exact initial_key ha hu
  · exact later_key ha hu (hb.resolve_left (by assumption))

end
end OddCoverSummary
#print axioms OddCoverSummary.regime_of_rows
