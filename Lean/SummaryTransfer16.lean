import SummarySets16

/-! The link from the integer scan to a prior budget separates two tasks.
The scan certifies the numerical threshold and membership. To use a row,
one still needs an actual rule with the corresponding lower and upper
bounds for the 140 vertices. -/
namespace OddCoverSummary
open Finset OddCoverShape OddCoverGroups OddCoverReserve OddCoverMixed OddCoverLive
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def Realizes (tag w : ℕ) : Prop :=
  let k := idx w
  let F := frame16 k.1
  let v := decodeV16 k.2.2
  let j := decodeQ16 k.2.1
  let D := leadingSite F v
  ∃ W : Rule, (∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0) ∧
    (tag = 0 → ∀ z ∈ F.active, W.mass z = 1) ∧
    ∀ i c t, (tag ≠ 0 → (fund w : ℝ) ≤ 120000 * D.funds 0 W i (c,t)) ∧
      1000000000 * priorCost D 0 12 9 W j (vertexCode (i,c,t)) ≤
        (ceiling w : ℝ) * D.funds 0 W i (c,t)

theorem Valid.regime {tag n lo hi : ℕ} {ws : List ℕ}
    (h : Valid tag n lo hi ws) (hs : ∀ w ∈ ws, Realizes tag w) :
    Regime16 (addresses ws) := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := address_mem.mp hk
  have hh := h.info hw
  obtain ⟨W,ha,hm,hb⟩ := hs w hw
  refine Or.inl ⟨W,ha,fun i c t => ?_⟩
  let D := leadingSite (frame16 (idx w).1) (decodeV16 (idx w).2.2)
  have hf : 20/3 ≤ D.funds 0 W i (c,t) := by
    by_cases hz : tag = 0
    · exact D.funds_floor W (hm hz) i (c,t)
    · have hmin : (800000 : ℝ) ≤ fund w := by exact_mod_cast hh.2.1.resolve_left hz
      have hh' : (800000 : ℝ) ≤ 120000 * D.funds 0 W i (c,t) :=
        hmin.trans ((hb i c t).1 hz)
      linarith only [hh']
  have he : (ceiling w : ℝ) ≤ 999999980 := by exact_mod_cast hh.1
  have hnn : 0 ≤ D.funds 0 W i (c,t) := (by norm_num : (0 : ℝ) ≤ 20/3).trans hf
  have hc := (hb i c t).2.trans (mul_le_mul_of_nonneg_right he hnn)
  exact ⟨hf, by linarith only [hc]⟩

end
end OddCoverSummary
#print axioms OddCoverSummary.Valid.regime
