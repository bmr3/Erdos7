import Invoice16
import BaseTest16

/-! Integer certification of one conditioned key. The same rule, stage,
scores and weights must pass at all 140 residual vertices. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoarse OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {F : Frame} {W : Rule} {A : PriceArrays} {M : ℕ} {w : Grid → ℕ}

def gross (S : Site F) (s : ℕ) (w : Grid → ℕ) (r : Places) :=
  ∑ z ∈ F.active, (6-x6 S s z r.1) * (20-y20 S s z r.2) * w z

def reserve (S : Site F) (s : ℕ) (w : Grid → ℕ) (r : Places) :=
  gross S s w r - 1000*OddCoverMixed.cost s

def Weighs (F : Frame) (W : Rule) (w : Grid → ℕ) :=
  ∀ z ∈ F.active, W.mass z = (w z:ℝ)/1000

lemma funds_eq (S : Site F) (s : ℕ) (r : Places) (hw : Weighs F W w)
    (h : 800000 ≤ reserve S s w r) :
    120000 * S.funds s W r.1 r.2 = (reserve S s w r:ℝ) := by
  have hp : 1000 * OddCoverMixed.cost s ≤ gross S s w r := by unfold reserve at h;omega
  unfold reserve Site.funds
  rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_ofNat,mul_sub,mul_sum]
  refine congrArg₂ (· - ·) ?_ (by ring)
  rw [gross,Nat.cast_sum]
  refine sum_congr rfl fun z hz => ?_
  have hx : x6 S s z r.1 ≤ 6 := (x6_le ..).trans (by decide)
  have hy : y20 S s z r.2 ≤ 20 := (y20_le ..).trans (by decide)
  rw [hw z hz,x6_eq,y20_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_sub hy]
  push_cast
  ring

def gate (S : Site F) (s : ℕ) (j : Quad) (o : Option Quad) (A : PriceArrays)
    (w : Grid → ℕ) (M : ℕ) :=
  ∀ r : Places, 800000 ≤ reserve S s w r ∧
    120000 * billN S s 12 9 (vertexCode r) A M j o ≤ 999999980 * reserve S s w r

theorem paid_of_gate (S : Site F) (s : ℕ) (j l : Quad) (o : Option Quad)
    (ho : o = some l ∨ o = none) (hw : Weighs F W w) (hs : Observes F W j l)
    (ha : GoodArrays F W A 1000000000) (hc : ArrayCaps F A M)
    (h : gate S s j o A w M) : Paid15 S j l := by
  refine ⟨s,12,9,W,by decide,by decide,hs,?_⟩
  intro i c t
  let r : Places := (i,c,t)
  obtain ⟨hm,hb⟩ := h r
  have h0 : (800000:ℝ) ≤ reserve S s w r := by exact_mod_cast hm
  have h1 : 120000 * (billN S s 12 9 (vertexCode r) A M j o : ℝ) ≤
      999999980 * (reserve S s w r : ℝ) := by exact_mod_cast hb
  have h2 := funds_eq S s r hw hm
  have h3 := billN_le ha (ha.slope_le hc) S s 12 9 (vertexCode r) j l o ho
  rw [Nat.cast_ofNat] at h3
  change 20/3 ≤ S.funds s W r.1 r.2 ∧ fullCost S s 12 9 W j l (vertexCode r) ≤
    (49999999/50000000) * S.funds s W r.1 r.2
  constructor
  · linarith only [h0,h2]
  · linarith only [h1,h2,h3]

end
end OddCoverInteger
#print axioms OddCoverInteger.funds_eq
#print axioms OddCoverInteger.paid_of_gate
