import Tariff15
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverHinge OddCoverSplit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {q : Axis (Fin n)} {qs : List (Axis (Fin n))}
  {b : Fin n → ℕ} {m : ℕ} {M : Finset (Fin n)}

structure Positive (L : Tariff) : Prop where
  order : ∀ {f g : ℕ → ℝ}, (∀ i, f i ≤ g i) → L f ≤ L g
  linear : ∀ a b : ℝ, ∀ f g : ℕ → ℝ,
    L (fun i => a*f i + b*g i) = a * L f + b * L g

variable {L G : Tariff}

lemma Positive.zero : Positive (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ _ _ _ => by simp⟩

lemma Positive.eval (j : ℕ) : Positive (fun f => f j) :=
  ⟨fun h => h j,fun _ _ _ _ => rfl⟩

lemma Positive.add (h : Positive L) (k : Positive G) : Positive (fun f => L f + G f) :=
  ⟨fun t => add_le_add (h.order t) (k.order t), fun a b f g => by rw [h.linear,k.linear];ring⟩

lemma Positive.smul {c : ℝ} (hc : 0 ≤ c) (h : Positive L) :
    Positive (fun f => c*L f) :=
  ⟨fun t => mul_le_mul_of_nonneg_left (h.order t) hc,fun a b f g => by rw [h.linear];ring⟩

lemma Positive.div {c : ℝ} (hc : 0 ≤ c) (h : Positive L) :
    Positive (fun f => L f/c) := by
  simpa only [div_eq_inv_mul] using Positive.smul (inv_nonneg.mpr hc) h

lemma Positive.sum (S : Finset ℕ) {B : ℕ → Tariff}
    (h : ∀ i ∈ S, Positive (B i)) : Positive (fun f => ∑ i ∈ S, B i f) := by
  refine ⟨fun t => sum_le_sum fun i hi => (h i hi).order t,?_⟩
  intro a b f g
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i hi => (h i hi).linear a b f g

lemma Positive.convex (h : Positive L) : ConvexOn ℝ Set.univ (fun x => L (ramp x)) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← h.linear]
  refine h.order fun i => ?_
  have hf : ConvexOn ℝ Set.univ (fun x : ℝ => max (x-i) 0) := by
    have hx : ConvexOn ℝ Set.univ (fun x : ℝ => x) := convexOn_id convex_univ
    simpa only [sub_eq_add_neg] using (hx.add_const (-(i:ℝ))).sup (convexOn_const 0 convex_univ)
  simpa only [smul_eq_mul,ramp] using hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

lemma Positive.mono (h : Positive L) : Monotone (fun x => L (ramp x)) :=
  fun _ _ he => h.order fun _ => max_le_max (sub_le_sub he le_rfl) le_rfl

lemma blend_pos (k j : ℕ) (hm : 0 < m) : Positive (blend k m j) := by
  change Positive (fun f => blend k m j f)
  unfold blend
  by_cases hl : m < k
  · have hh := frac12_bounds k hm
    simp only [if_pos hl]
    by_cases hj : j = 0
    · simp only [if_pos hj];exact Positive.eval _
    · simp only [if_neg hj]
      exact (Positive.smul (sub_nonneg.mpr hh.2) (Positive.eval _)).add
        (Positive.smul hh.1 (Positive.eval _))
  · simp only [if_neg hl];exact Positive.eval 1

theorem future_pos (i : Fin n) (hc : ∀ q ∈ qs, Correct q (threshold q.p))
    (hm : 0 < m) (b : Fin n → ℕ) (M : Finset (Fin n)) :
    Positive (future i qs m b M) := by
  induction qs generalizing m b M with
  | nil => exact Positive.zero
  | cons q qs ih =>
    change Positive (fun f => future i (q::qs) m b M f)
    simp only [future,instant]
    refine Positive.add (Positive.div (hc q (List.mem_cons_self ..)).2.1.le ?_) ?_
    · refine Positive.sum _ fun r _ => Positive.smul (geom_nonneg q r) ?_
      by_cases hr : live q qs M r i
      · simp only [if_pos hr];exact blend_pos _ _ hm
      · simp only [if_neg hr];exact Positive.zero
    · refine Positive.sum _ fun j hj => Positive.smul (q.law_nonneg q.total j hj) ?_
      exact ih (fun r hr => hc r (List.mem_cons_of_mem _ hr)) (Nat.mul_pos hm (Nat.succ_pos _)) _ _

end
end OddCoverGroups
#print axioms OddCoverGroups.future_pos
