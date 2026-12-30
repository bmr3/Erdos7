import LeafRule16
import Gate16

/-! Integer checks for the secondary records. The rule fixes the weights
before checking the residual vertices. Their reserve floor is already
certified by the row audit. The new comparison uses each selected
numerator, including the 49-dependent ones. -/
namespace OddCoverSecondary
open Finset OddCoverShape OddCoverMixed OddCoverGroups OddCoverReserve
open OddCoverInteger OddCoverCoarse OddCoverSlots OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

def weight16 (e : Entry) (z : Grid) : ℕ := e.weight (F16.idx z)

variable {D : Site F16} {e : Entry} {w : ℕ} {r : Record} {j : ℕ} {p : Quad}

lemma selector_weighs (hm : D.Matches r.stage e) (hv : Valid e w) (q p : Quad) :
    Weighs F16 (selector16 r hm hv q p) (weight16 e) :=
  fun z hz => tableRule_mass hm hv _ _ z hz

lemma reserve_floor (hm : D.Matches r.stage e) (hv : Valid e w)
    (hw : w ∈ OddCoverAudit.rows) (t : Places) :
    1000000 ≤ OddCoverInteger.reserve D r.stage (weight16 e) t := by
  -- Scores do not affect the reserve. Use any two valid codes.
  let W := selector16 r hm hv (decodeQ16 0) (decodeQ16 0)
  have hw' : Weighs F16 W (weight16 e) := selector_weighs hm hv _ _
  have he : D.funds r.stage W t.1 t.2 = supportMass w (vertexCode t) :=
    Site.funds_match hm hv _ _ _ _
  have hp := (OddCoverGap.uniform hw (vertexCode t)).2.1
  have hg : 120000 * D.funds r.stage W t.1 t.2 =
      (gross D r.stage (weight16 e) t : ℝ) - 1000 * (cost r.stage:ℝ) := by
    rw [Site.funds,mul_sub,mul_sum]
    refine congrArg₂ (· - ·) ?_ (by ring)
    rw [gross,Nat.cast_sum]
    refine sum_congr rfl fun z hz => ?_
    have hx : x6 D r.stage z t.1 ≤ 6 := (x6_le ..).trans (by decide)
    have hy : y20 D r.stage z t.2 ≤ 20 := (y20_le ..).trans (by decide)
    rw [hw' z hz,x6_eq,y20_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_sub hy]
    push_cast
    ring
  have h : 1000000 + 1000 * cost r.stage ≤ gross D r.stage (weight16 e) t := by
    have : (1000000:ℝ) + 1000 * cost r.stage ≤ gross D r.stage (weight16 e) t := by
      linarith only [hp,he,hg]
    exact_mod_cast this
  exact Nat.le_sub_of_add_le h

def recordGate (D : Site F16) (r : Record) (e : Entry) (j : ℕ) (p : Quad)
    (A : PriceArrays) (M : ℕ) : Prop :=
  ∀ t : Places,
    120000 * billN D r.stage 12 9 (vertexCode t) A M (decodeQ16 j) (some p) ≤
    r.ratio (quadCode p).val * OddCoverInteger.reserve D r.stage (weight16 e) t

lemma gate_of_record (hd : (D.row,D.col,D.bl) = decodeV16 47)
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) (quadCode p).val r e w)
    {A : PriceArrays} {M : ℕ} (h : recordGate D r e j p A M) :
    gate D r.stage (decodeQ16 j) (some p) A (weight16 e) M := by
  intro t
  exact ⟨(by decide : 800000 ≤ 1000000).trans
      (reserve_floor (match_of_choice hd H) H.valid H.member t),
    (h t).trans (Nat.mul_le_mul_right _
      ((of_decide_eq_true H.checked).2.2.trans (limit_le r.j)))⟩

def LeafGate16 : Prop :=
  ∀ (D : Site F16) (hd : (D.row,D.col,D.bl) = decodeV16 47)
    (j : ℕ) (_ : j = 11 ∨ j = 151 ∨ j = 207) (p : Quad)
    (r : Record) (e : Entry) (w : ℕ)
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) (quadCode p).val r e w),
    ∃ (A : PriceArrays) (M : ℕ),
      GoodArrays F16 (selector16 r (match_of_choice hd H) H.valid (decodeQ16 j) p)
        A 1000000000 ∧ ArrayCaps F16 A M ∧ recordGate D r e j p A M

theorem leaf_upper_of_gate (h : LeafGate16) : LeafUpper16 := by
  intro D hd j hj p r e w H k
  obtain ⟨A,M,ha,hc,hb⟩ := h D hd j hj p r e w H
  obtain ⟨t,rfl⟩ := vertexCode.surjective k
  have hm := match_of_choice hd H
  let W := selector16 r hm H.valid (decodeQ16 j) p
  have hw : Weighs F16 W (weight16 e) := selector_weighs hm H.valid _ _
  have hf := funds_eq D r.stage t hw (gate_of_record hd H hb t).1
  have he : D.funds r.stage W t.1 t.2 = supportMass w (vertexCode t) :=
    Site.funds_match hm H.valid _ _ _ _
  rw [he] at hf
  have hg : 120000 * (billN D r.stage 12 9 (vertexCode t) A M (decodeQ16 j) (some p):ℝ) ≤
      (r.ratio (quadCode p).val:ℝ) *
        (OddCoverInteger.reserve D r.stage (weight16 e) t:ℝ) := by exact_mod_cast hb t
  rw [← hf] at hg
  have hu := billN_le ha (ha.slope_le hc) D r.stage 12 9 (vertexCode t)
    (decodeQ16 j) p (some p) (.inl rfl)
  rw [Nat.cast_ofNat] at hu
  linarith only [hu,hg]

theorem special_of_leaf_gate (h : LeafGate16) : Regime16 special16 :=
  special_of_leaf_upper (leaf_upper_of_gate h)

end
end OddCoverSecondary
#print axioms OddCoverSecondary.reserve_floor
#print axioms OddCoverSecondary.gate_of_record
#print axioms OddCoverSecondary.leaf_upper_of_gate
#print axioms OddCoverSecondary.special_of_leaf_gate
#check OddCoverSecondary.special_of_leaf_gate
