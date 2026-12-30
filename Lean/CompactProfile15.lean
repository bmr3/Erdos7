import CompactTariff15
import Profiles15

/-! The profile of one cofactor after increasing the cutoffs. The discount
at 7 affects only its zero state. Every subsequent probability is given
by a finite sum ending at product 15 plus a single tail mass. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverTriple OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {ι : Type*} {n : ℕ} {d : Table n} {K : Finset (Fin n)}

def firstCollapse (p : ℕ) (c γ : ℝ) (r : ℕ) (G : ℕ → ℝ) :=
  collapse p c r 1 G + (if r = 0 then (γ-1)*(1-c/p)*G 1 else 0)

theorem firstCollapse_eq (N : ℕ) (hN : 15 ≤ N) (q : Axis ι)
    {r : ℕ} (hr : r ≤ q.H) (γ : ℝ) (G : ℕ → ℝ) :
    (∑ j ∈ (grow N q).levels, ((if j = 0 then γ else 1) * (grow N q).law 1 j) *
      (if r ≤ j then G (min 16 (j+1)) else 0)) = firstCollapse q.p q.c γ r G := by
  have hz : 1 ≤ (grow N q).H := (by omega : 1 ≤ N).trans (le_max_left _ _)
  have he (j : ℕ) : ((if j = 0 then γ else 1) * (grow N q).law 1 j) *
      (if r ≤ j then G (min 16 (j+1)) else 0) =
      (grow N q).law 1 j * (if r ≤ j then G (min 16 (j+1)) else 0) +
        (if j = 0 then (if r = 0 then (γ-1)*(1-q.c/q.p)*G 1 else 0) else 0) := by
    by_cases hj : j = 0
    · subst j
      rw [law_zero _ hz]
      change ((if 0 = 0 then γ else 1) * (1-q.c/q.p)) * _ = (1-q.c/q.p) * _ + _
      by_cases h : r = 0 <;> simp [h]
      ring
    · simp [hj]
  have he' := grow_collapse N hN q (show 0 < 1 by decide) hr G
  simp only [one_mul,show min 16 1 = 1 by decide] at he'
  have h0 : 0 ∈ (grow N q).levels := mem_range.mpr (Nat.succ_pos _)
  simp only [he,sum_add_distrib,he',sum_ite_eq',if_pos h0,firstCollapse]

def compactLater (d : Table n) (i : Fin n) (k : Fin 3) (x y : ℝ) (f : ℕ → ℝ) :=
  let q := axisK d (knob k) (knob_le k)
  firstCollapse q.p q.c (gamma7 (knob k) x y) (q.d i)
    (fun a => compactFuture i (rest d) a (q.d i) f)

def compactAfter (d : Table n) (W : Rule) (i : Fin n) (z : Grid) (f : ℕ → ℝ) :=
  ∑ k, mix W z k * compactLater d i k (W.x z).val (W.y z).val f

lemma compactLater_eq (N : ℕ) (hN : 15 ≤ N) (d : Table n) (i : Fin n)
    (k : Fin 3) (x y : ℝ) (f : ℕ → ℝ) :
    compactLater d i k x y f =
    let q := grow N (axisK d (knob k) (knob_le k))
    ∑ j ∈ q.levels, ((if j = 0 then gamma7 (knob k) x y else 1) * q.law 1 j) *
      future i ((rest d).map (grow N)) (j+1) q.d (keep q univ j) f := by
  let p := axisK d (knob k) (knob_le k)
  let q := grow N p
  unfold compactLater
  dsimp only
  rw [← firstCollapse_eq N hN p (p.hd i)]
  refine sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl ?_
  rw [future_compact N hN i (rest d) (Nat.succ_pos _) q.d (keep q univ j) (q.d i) Iff.rfl f]
  simp only [keep,mem_filter,mem_univ,true_and]
  rfl

theorem compactLater_pos (d : Table n) (i : Fin n) (k : Fin 3) {x y : ℝ}
    (hx : x ≤ 4) (hy : y ≤ 4) : Positive (compactLater d i k x y) := by
  let q := grow 15 (axisK d (knob k) (knob_le k))
  have hc : ∀ r ∈ rest d, Correct r (threshold r.p) := correct_later7 d 0 (knob_le k) 0 0
  change Positive (fun f => compactLater d i k x y f)
  simp only [compactLater_eq 15 le_rfl]
  refine Positive.sum _ fun j hj =>
    Positive.smul (mul_nonneg ?_ (q.law_nonneg q.total j hj))
      (future_pos _ (grow_caps 15 _ hc) (Nat.succ_pos _) _ _)
  split
  · exact (gamma7_bounds (knob_le k) hx hy).1
  · exact zero_le_one

theorem compactAfter_pos (d : Table n) (W : Rule) (i : Fin n) (z : Grid) :
    Positive (compactAfter d W i z) := by
  change Positive (fun f => compactAfter d W i z f)
  unfold compactAfter
  refine positive_sum _ fun k _ => Positive.smul (mix_nn W z k) (compactLater_pos _ _ _ ?_ ?_)
  · exact_mod_cast (show (W.x z).val ≤ 4 by omega)
  · exact_mod_cast (show (W.y z).val ≤ 4 by omega)

end
end OddCoverSlots
#print axioms OddCoverSlots.compactLater_eq
#print axioms OddCoverSlots.compactAfter_pos
