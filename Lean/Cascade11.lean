import Fibres11
namespace OddCoverLive
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*}

def active (qs : List (Axis ι)) (i : ι) := ∃ q ∈ qs, 0 < q.d i

def endpoints (q : Axis ι) (qs : List (Axis ι)) (S : Finset ι) :=
  S.filter (fun i => 0 < q.d i ∧ ¬active qs i)

/-- Each coordinate is an arbitrary natural word. Only its low digits count. -/
def matchesWord : List (Axis ι) → ι → (ℕ → ℕ) → Prop
  | [], _, _ => True
  | q::qs, i, x => q.Hit i (x 0) ∧ matchesWord qs i (fun n => x (n+1))

/-- Every word hits a cylinder with positive depth and full weight. -/
def Covers (S : Finset ι) (qs : List (Axis ι)) (w : ι → ℝ) :=
  ∀ x, ∃ i ∈ S, 1 ≤ w i ∧ active qs i ∧ matchesWord qs i x

lemma slice {S : Finset ι} {q : Axis ι} {qs : List (Axis ι)} {w : ι → ℝ}
    (hc : Covers S (q::qs) w) (z : ℕ) (hz : z ∈ q.good (endpoints q qs S) w) :
    Covers S qs (q.actual z w) := by
  intro x
  obtain ⟨i, hi, hw, ha, hx⟩ := hc (fun n => Nat.casesOn n z x)
  change q.Hit i z ∧ matchesWord qs i x at hx
  refine ⟨i, hi, by simp [Axis.actual,hx.1,hw], ?_, hx.2⟩
  by_contra hn
  apply (mem_filter.mp hz).2
  refine ⟨i, mem_filter.mpr ⟨hi, ?_, hn⟩, hw, hx.1⟩
  obtain ⟨r, hr, hd⟩ := ha
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hd
  · exact (hn ⟨r, hr, hd⟩).elim

def charge (S : Finset ι) : List (Axis ι) → (ι → ℝ) → ℝ
  | [], _ => 0
  | q::qs, w => q.loss (endpoints q qs S) w +
      ∑ k ∈ q.levels, q.law 1 k * charge S qs (q.accept k w)

def first (S : Finset ι) (q : Axis ι) (qs : List (Axis ι)) (w : ι → ℝ) (b : ℝ) :=
  q.loss (endpoints q qs S) w +
      ∑ k ∈ q.levels, q.law b k * charge S qs (q.accept k w)

namespace Axis
variable (p q : Axis ι)

def F (x : ℝ) : ℝ := max (1-q.c+q.c*(q.pad+x)) 0

lemma F_mono : Monotone q.F := by
  intro x y h
  exact max_le_max (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) q.hc)) le_rfl

lemma F_convex : ConvexOn ℝ Set.univ q.F := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply max_le
  · apply le_trans _ (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left (1-q.c+q.c*(q.pad+x)) (0:ℝ)) ha)
      (mul_le_mul_of_nonneg_left (le_max_left (1-q.c+q.c*(q.pad+y)) (0:ℝ)) hb))
    apply le_of_eq
    linear_combination (q.c - 1 - q.c*q.pad) * hab
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

lemma switch (j z : ℕ) (w : ι → ℝ) :
    q.accept j (p.actual z w) = p.actual z (q.accept j w) := by
  funext i
  by_cases h : p.Hit i z <;> simp [actual,accept,h]

lemma switch' (j k : ℕ) (w : ι → ℝ) :
    q.accept j (p.accept k w) = p.accept k (q.accept j w) := by
  funext i
  by_cases h : p.d i ≤ k <;> simp [accept,h]

lemma compare_loss (L : Finset ι) (U : Finset ℕ) (hsub : U ⊆ p.words)
    {a b : ℝ} (ha : 0 ≤ a) (hd : a ≤ p.c/p.size)
    (hm : (∑ _z ∈ U, a) ≤ b) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ z ∈ U, a * q.loss L (p.actual z w)) ≤
      ∑ k ∈ p.levels, p.law b k * q.loss L (p.accept k w) := by
  have hn := nested L U (fun _ => a) p.levels (p.law b) p.Hit p.d
    (fun i => w i / (q.p:ℝ)^q.d i) q.F (fun _ _ => ha)
    (by rw [p.law_mass]; exact hm) (p.caps U hsub ha hd hm)
    (fun i => div_nonneg (hw i) (pow_nonneg q.pposR.le _))
    q.F_convex q.F_mono (le_max_right _ _)
  simpa only [F,loss,budget,accept,actual,ite_div,zero_div] using hn

end Axis

lemma swapSum {α β : Type*} (U : Finset α) (V : Finset β)
    (A : α → ℝ) (B : β → ℝ) (f : α → β → ℝ) :
    (∑ z ∈ U, A z * ∑ k ∈ V, B k * f z k) =
      ∑ k ∈ V, B k * ∑ z ∈ U, A z * f z k := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A full continuation, on any number of remaining axes, is dominated by
the nested law for a single actual fibre. -/
theorem compare_charge (S : Finset ι) (p : Axis ι) (qs : List (Axis ι))
    (U : Finset ℕ) (hsub : U ⊆ p.words)
    {a b : ℝ} (ha : 0 ≤ a) (hd : a ≤ p.c/p.size)
    (hm : (∑ _z ∈ U, a) ≤ b) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ z ∈ U, a * charge S qs (p.actual z w)) ≤
      ∑ k ∈ p.levels, p.law b k * charge S qs (p.accept k w) := by
  induction qs generalizing w with
  | nil => simp [charge]
  | cons q qs ih =>
    simp only [charge, mul_add, sum_add_distrib]
    apply add_le_add (p.compare_loss q _ U hsub ha hd hm hw)
    rw [swapSum U q.levels (fun _ => a) (q.law 1)
      (fun z j => charge S qs (q.accept j (p.actual z w))),
      swapSum p.levels q.levels (p.law b) (q.law 1)
      (fun k j => charge S qs (q.accept j (p.accept k w)))]
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (q.law_nonneg q.total j hj)
    simp only [p.switch, p.switch']
    exact ih (q.accept_nn j hw)

theorem first_step {S : Finset ι} {q : Axis ι} {qs : List (Axis ι)}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : Covers S (q::qs) w)
    (ih : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → Covers S qs u → 1 ≤ charge S qs u)
    {b : ℝ} (hb : q.c/q.p ≤ b) (hl : 1 - q.loss (endpoints q qs S) w ≤ b) :
    1 ≤ first S q qs w b := by
  let L := endpoints q qs S
  obtain ⟨a, ha, hd, hc1, hm⟩ := q.survive L w hw hb hl
  apply le_trans hc1
  apply add_le_add le_rfl
  apply le_trans _ (compare_charge S q qs (q.good L w) (filter_subset _ _) ha hd hm hw)
  apply sum_le_sum
  intro z hz
  exact le_mul_of_one_le_right ha (ih _ (q.actual_nn z hw) (slice hc z hz))

theorem necessary {S : Finset ι} {qs : List (Axis ι)} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : Covers S qs w) : 1 ≤ charge S qs w := by
  induction qs generalizing w with
  | nil =>
    obtain ⟨_,_,_,⟨_, he, _⟩,_⟩ := hc (fun _ => 0)
    cases he
  | cons q qs ih =>
    exact first_step hw hc (fun _ => ih) q.total
      (sub_le_self _ (le_max_right _ _))

theorem discounted {S : Finset ι} {q : Axis ι} {qs : List (Axis ι)} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : Covers S (q::qs) w)
    {b : ℝ} (hb : q.c/q.p ≤ b) (hl : 1 - q.loss (endpoints q qs S) w ≤ b) :
    1 ≤ first S q qs w b :=
  first_step hw hc (fun _ => necessary) hb hl

end
end OddCoverLive
#print axioms OddCoverLive.compare_charge
#print axioms OddCoverLive.necessary
#print axioms OddCoverLive.discounted
