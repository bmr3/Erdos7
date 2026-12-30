import Nested7
import Hinge10

/-!
# Spatial credit at the prime 7

This module works with the live submeasure after paying the loss at 7.
The forbidden fraction in the density formula is the fraction used by
that construction. A count of compatible labels alone need not be a
lower bound on the actual union, since the labels may overlap.
-/
namespace OddCoverSpatial
open Finset OddCoverNested OddCoverHinge
noncomputable section

def live (α : ℝ) : ℝ := min 1 (3/2 * (1-α))
def paid (α : ℝ) : ℝ := max 0 ((3*α-1)/2)
def discount (h : ℝ) : ℝ := max 0 ((6*h-7)/28)

/-- For h ≤ 4 the outer maximum is redundant. It also permits stronger
local information where the live mass falls below the depth-one cap. -/
def atom (h : ℝ) : ℝ := max 0 (11/14 - discount h)

/-- Index i refers to prefix depth i+1. -/
def cap (i : ℕ) : ℝ := (3/2) / (7:ℝ)^(i+1)

lemma cap_zero : cap 0 = 3/14 := by norm_num [cap]

lemma cap_nonneg (i : ℕ) : 0 ≤ cap i := by unfold cap; positivity

lemma cap_anti : Antitone cap := by
  intro i j hij
  unfold cap
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij 1))

lemma atom_nonneg (h : ℝ) : 0 ≤ atom h := le_max_left _ _

lemma atom_le (h : ℝ) : atom h ≤ 11/14 := by
  unfold atom discount
  exact max_le (by norm_num) (sub_le_self _ (le_max_left _ _))

lemma atom_four {h : ℝ} (hh : h ≤ 4) : atom h = 11/14 - max 0 ((6*h-7)/28) := by
  unfold atom discount
  apply max_eq_right
  exact sub_nonneg.mpr (max_le (by norm_num) (by linarith))

lemma live_paid (α : ℝ) : live α + paid α = 1 := by
  unfold live paid
  rcases le_total 0 ((3*α-1)/2) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_left (by linarith), add_zero]

theorem live_cap {h α : ℝ} (ha : 1/6 + h/7 ≤ α) :
    live α ≤ atom h + cap 0 := by
  rw [cap_zero]
  have hu : discount h ≤ paid α :=
    max_le_max le_rfl (by linarith)
  have hlo : 11/14 - discount h ≤ atom h := le_max_right _ _
  linarith [live_paid α]

/-- Enlarge the actual fraction a to min(1,y/6), where y/6 bounds the
union and includes at least the base and h first-level labels. Charge
this enlargement to the same first-stage positive part used by the sieve. -/
theorem paid_enlargement {h a y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : a ≤ y/6)
    (hh : 1/6+h/7 ≤ y/6) :
    let α := min 1 (y/6)
    a ≤ α ∧ 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ live α ∧ live α + paid α = 1 ∧
    paid α ≤ max (y-2) 0 / 4 ∧ live α ≤ atom h + cap 0 := by
  have hα : min 1 (y/6) ≤ 1 := min_le_left _ _
  refine ⟨le_min ha' hy, ha.trans (le_min ha' hy), hα, le_min (by norm_num) (by linarith), live_paid _, ?_, ?_⟩
  · unfold paid
    have hz := min_le_right (1:ℝ) (y/6)
    apply max_le
    · exact div_nonneg (le_max_right _ _) (by norm_num)
    · linarith [le_max_left (y-2) (0:ℝ)]
  · rcases le_total (y/6) 1 with h₁ | h₁
    · rw [min_eq_right h₁]
      exact live_cap hh
    · rw [min_eq_left h₁]
      simpa [live] using add_nonneg (atom_nonneg h) (cap_nonneg 0)

variable {Ω : Type*}

/-- An unnormalised ordered-increment inequality. Extra comparison mass
is allowed only in the constant term, whose sign is explicit. -/
theorem live_increments (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ z ∈ S, 0 ≤ p z)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (b : ℝ) (hb : 0 ≤ f b) (w a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hw : ∀ i < n, 0 ≤ w i) (hX : ∀ i < n, ∀ z ∈ S, X i z ∈ Set.Icc (0:ℝ) 1)
    (hcap : ∀ i < n, ∑ z ∈ S, p z * X i z ≤ a i)
    {m : ℝ} (hm : ∑ z ∈ S, p z ≤ m) :
    ∑ z ∈ S, p z * f (b + ∑ i ∈ range n, w i * X i z)
      ≤ m*f b + ∑ i ∈ range n, a i *
        (f (b + ∑ j ∈ range (i+1), w j) - f (b + ∑ j ∈ range i, w j)) := by
  let g := fun k => f (b + ∑ j ∈ range k, w j)
  have hpoint (z : Ω) (hz : z ∈ S) :
      f (b + ∑ i ∈ range n, w i * X i z) ≤
        f b + ∑ i ∈ range n, X i z * (g (i+1) - g i) := by
    simpa [g] using ordered_increments ({()} : Finset Unit) (fun _ => 1)
      (by simp) (by simp) f hf hmono b w (fun j => X (j-1) z) (fun i _ => X i z)
      n hw (fun i hi _ _ => hX i hi z hz) (by simp)
  apply (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hpoint z hz) (hp z hz)).trans
  simp only [mul_add, mul_sum]
  rw [sum_add_distrib, ← sum_mul, sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_right hm hb) (sum_le_sum fun i hi => ?_)
  have hi' := mem_range.mp hi
  have hD : 0 ≤ g (i+1) - g i := by
    apply sub_nonneg.mpr
    apply hmono
    rw [sum_range_succ]
    exact add_le_add le_rfl (le_add_of_nonneg_right (hw i hi'))
  simpa only [sum_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hcap i hi') hD

/-- All strictly positive depths retain their original prices. For a list
of n+1 labels, e i is the depth minus one. Equal consecutive e's give
zero mass to the intermediate states. -/
def positive (e : ℕ → ℕ) (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  prefixLaw (fun i => cap (e i)) (fun i => g (i+1)) n

lemma positive_total (e : ℕ → ℕ) (n : ℕ) (he : e 0 = 0) :
    positive e n (fun _ => 1) = 3/14 := by simp [positive, prefix_identity, he, cap_zero]

lemma positive_nonneg (e : ℕ → ℕ) (n : ℕ) (he : Monotone e)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) : 0 ≤ positive e n g := by
  refine add_nonneg (sum_nonneg fun i _ => mul_nonneg ?_ (hg _)) (mul_nonneg (cap_nonneg _) (hg _))
  exact sub_nonneg.mpr (cap_anti (he (Nat.le_succ i)))

lemma atoms_identity (h : ℝ) (e : ℕ → ℕ) (n : ℕ) (he : e 0 = 0) (g : ℕ → ℝ) :
    (atom h + cap 0)*g 0 + (∑ i ∈ range (n+1), cap (e i) * (g (i+1) - g i)) =
      atom h*g 0 + positive e n g := by
  rw [positive, prefix_identity, sum_range_succ', he]
  ring

/-- Comparison for all live prefixes at one anchor, including repeated
depths and zero live mass. The first label is at depth one. -/
theorem spatial_seven (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ z ∈ S, 0 ≤ p z)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (b : ℝ) (hb : 0 ≤ f b) (w : ℕ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (e : ℕ → ℕ) (he : e 0 = 0)
    (hw : ∀ i ≤ n, 0 ≤ w i) (hX : ∀ i ≤ n, ∀ z ∈ S, X i z ∈ Set.Icc (0:ℝ) 1)
    (hcap : ∀ i ≤ n, ∑ z ∈ S, p z * X i z ≤ cap (e i))
    {α h : ℝ} (hm : ∑ z ∈ S, p z ≤ live α) (ha : live α ≤ atom h + cap 0) :
    (∑ z ∈ S, p z * f (b + ∑ i ∈ range (n+1), w i * X i z)) ≤
      atom h*f b + positive e n (fun k => f (b + ∑ i ∈ range k, w i)) := by
  have ht := live_increments S p hp f hf hmono b hb w (fun i => cap (e i)) X (n+1)
    (fun i hi => hw i (Nat.le_of_lt_succ hi)) (fun i hi => hX i (Nat.le_of_lt_succ hi))
    (fun i hi => hcap i (Nat.le_of_lt_succ hi)) (hm.trans ha)
  have ha' := atoms_identity h e n he (fun k => f (b + ∑ i ∈ range k, w i))
  simp only [range_zero, sum_empty, add_zero] at ha'
  exact ht.trans_eq ha'

/-- Derive both live bounds from a density bound relative to uniform mass u
on the live set. The uniform mass of a live prefix is at most that of the
full prefix. The argument also applies to fractional indicators. -/
lemma density_caps (S : Finset Ω) (p u : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (e : ℕ → ℕ) {α : ℝ}
    (ht : ∑ z ∈ S, p z ≤ 1) (hu : ∑ z ∈ S, u z ≤ 1-α)
    (hd : ∀ z ∈ S, p z ≤ 3/2 * u z)
    (hX : ∀ i ≤ n, ∀ z ∈ S, 0 ≤ X i z)
    (hpre : ∀ i ≤ n, ∑ z ∈ S, u z * X i z ≤ 1/7^(e i+1)) :
    (∑ z ∈ S, p z ≤ live α) ∧
    (∀ i ≤ n, ∑ z ∈ S, p z * X i z ≤ cap (e i)) := by
  constructor
  · refine le_min ht ((sum_le_sum hd).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · intro i hi
    calc
      _ ≤ 3/2 * ∑ z ∈ S, u z * X i z := by
        rw [mul_sum]
        refine sum_le_sum fun z hz => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hd z hz) (hX i hi z hz)
      _ ≤ 3/2 * (1 / 7^(e i+1)) := mul_le_mul_of_nonneg_left (hpre i hi) (by norm_num)
      _ = cap (e i) := by unfold cap; ring

/-- In the four-label case the coefficient of the zero atom is exactly
11/14 - max(0,(6h-7)/28) in the upper comparison. -/
theorem four_labels (S : Finset Ω) (p u : Ω → ℝ) (hp : ∀ z ∈ S, 0 ≤ p z)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (b : ℝ) (hb : 0 ≤ f b) (w : ℕ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (e : ℕ → ℕ) (he : e 0 = 0)
    (hw : ∀ i ≤ n, 0 ≤ w i) (hX : ∀ i ≤ n, ∀ z ∈ S, X i z ∈ Set.Icc (0:ℝ) 1)
    {α h : ℝ} (hh : h ≤ 4) (hα : 1/6 + h/7 ≤ α)
    (ht : ∑ z ∈ S, p z ≤ 1) (hu : ∑ z ∈ S, u z ≤ 1-α)
    (hd : ∀ z ∈ S, p z ≤ 3/2 * u z)
    (hpre : ∀ i ≤ n, ∑ z ∈ S, u z * X i z ≤ 1/7^(e i+1)) :
    (∑ z ∈ S, p z * f (b + ∑ i ∈ range (n+1), w i * X i z)) ≤
      (11/14 - max 0 ((6*h-7)/28))*f b +
      positive e n (fun k => f (b + ∑ i ∈ range k, w i)) := by
  obtain ⟨hm, hc⟩ := density_caps S p u X n e ht hu hd
    (fun i hi z hz => (hX i hi z hz).1) hpre
  rw [← atom_four hh]
  exact spatial_seven S p hp f hf hmono b hb w X n e he hw hX hc hm (live_cap hα)

/-- A cofactor's price evaluated on loads, and at geometric hinge bounds.
The zero-th entry is unused. -/
def row (J : ℕ) (a : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ j ∈ range J, a (j+1) * hinge (j+1) x

def price (J : ℕ) (a H : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range J, a (j+1) * H (j+1)

lemma row_nonneg {J x : ℕ} {a : ℕ → ℝ} (ha : ∀ j < J, 0 ≤ a (j+1)) : 0 ≤ row J a x :=
  sum_nonneg fun j hj => mul_nonneg (ha j (mem_range.mp hj)) (by unfold hinge; positivity)

lemma row_integral (S : Finset Ω) (p : Ω → ℝ) (X : Ω → ℕ)
    {J : ℕ} (a H : ℕ → ℝ) (ha : ∀ j < J, 0 ≤ a (j+1))
    (hH : ∀ j < J, (∑ z ∈ S, p z * hinge (j+1) (X z)) ≤ H (j+1)) :
    (∑ z ∈ S, p z * row J a (X z)) ≤ price J a H := by
  simp only [row, price, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  simpa only [mul_sum, mul_left_comm (a (j+1))] using
    mul_le_mul_of_nonneg_left (hH j hj') (ha j hj')

variable {T : Type*}

/-- Zero and positive depths for a cofactor must use the same placement t.
The supremum over placements comes after combining the two price rows.
Only the constant is charged to the survivor mass M. The upper estimate
keeps its undiscounted coefficient 11/14 when the zero-depth constant
is nonnegative. -/
theorem paired_rows (S : Finset Ω) (p w h : Ω → ℝ) (V : Finset T) (t : T) (ht : t ∈ V)
    (X : T → Ω → ℕ) (L Z P : Ω → ℝ)
    (H G : T → ℕ → ℝ) (a b : ℕ → ℝ) {J : ℕ} {M d₀ dPlus : ℝ}
    (hp : ∀ z ∈ S, 0 ≤ p z) (hw : ∀ z ∈ S, p z ≤ w z) (hm : ∑ z ∈ S, p z = M)
    (ha : ∀ j < J, 0 ≤ a (j+1)) (hb : ∀ j < J, 0 ≤ b (j+1)) (hd : 0 ≤ d₀)
    (hL : ∀ z ∈ S, L z ≤ atom (h z) * Z z + P z)
    (hZ : ∀ z ∈ S, Z z ≤ d₀ + row J b (X t z))
    (hP : ∀ z ∈ S, P z ≤ dPlus + row J a (X t z))
    (hH : ∀ j < J, (∑ z ∈ S, w z * hinge (j+1) (X t z)) ≤ H t (j+1))
    (hG : ∀ j < J, (∑ z ∈ S, w z * atom (h z) * hinge (j+1) (X t z)) ≤ G t (j+1)) :
    (∑ z ∈ S, p z * L z) ≤ (dPlus + 11/14*d₀)*M +
      V.sup' ⟨t,ht⟩ (fun v => price J a (H v) + price J b (G v)) := by
  have hpoint (z : Ω) (hz : z ∈ S) :
      p z * L z ≤ (dPlus + 11/14*d₀)*p z + w z * row J a (X t z) +
        w z * atom (h z) * row J b (X t z) := by
    have h₁ := (hL z hz).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hZ z hz) (atom_nonneg _)) (hP z hz))
    have h₂ := mul_le_mul_of_nonneg_right (atom_le (h z)) hd
    have h₃ : L z ≤ (dPlus + 11/14*d₀) +
        (row J a (X t z) + atom (h z) * row J b (X t z)) := by linarith
    apply (mul_le_mul_of_nonneg_left h₃ (hp z hz)).trans
    rw [mul_add, mul_comm (p z) (dPlus + 11/14*d₀), add_assoc]
    apply add_le_add le_rfl
    rw [mul_assoc (w z), ← mul_add]
    exact mul_le_mul_of_nonneg_right (hw z hz)
      (add_nonneg (row_nonneg ha) (mul_nonneg (atom_nonneg _) (row_nonneg hb)))
  apply (sum_le_sum hpoint).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hm, add_assoc]
  apply add_le_add le_rfl
  exact (add_le_add (row_integral S w (X t) a (H t) ha hH)
    (row_integral S (fun z => w z * atom (h z)) (X t) b (G t) hb hG)).trans
    (le_sup' (fun v => price J a (H v) + price J b (G v)) ht)

/-- When both powers 7 and 49 have four marked labels, the outer maximum
still does not bind. The formula uses the common denominator 196. -/
theorem atom_seven_two {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    atom (x+y/7) = (154 - max 0 (42*x+6*y-49))/196 := by
  unfold atom discount
  rw [max_eq_right (sub_nonneg.mpr (max_le (by norm_num) (by linarith)))]
  rcases le_total 0 (42*x+6*y-49) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-- The second discounted atom for the special case of height one at 11. -/
def atom11 (s : ℝ) : ℝ := (6 - max 0 (s-3))/7

lemma atom11_bounds {s : ℝ} (hs : s ≤ 5) : 0 ≤ atom11 s ∧ atom11 s ≤ 6/7 := by
  unfold atom11
  exact ⟨div_nonneg (sub_nonneg.mpr (max_le (by norm_num) (by linarith))) (by norm_num),
    div_le_div_of_nonneg_right (sub_le_self _ (le_max_left _ _)) (by norm_num)⟩

lemma atom11_live {s α : ℝ} (hα : (1+s)/11 ≤ α) :
    min 1 (11/7*(1-α)) ≤ atom11 s + 1/7 := by
  unfold atom11
  rcases le_total 0 (s-3) with h | h
  · rw [max_eq_right h]
    exact (min_le_right _ _).trans (by linarith)
  · rw [max_eq_left h]
    exact (min_le_left _ _).trans (by linarith)

/-- At height one every nonconstant prefix at 11 has the same cap. This
yields exactly two comparison atoms even with repeated indicators. -/
theorem spatial_eleven (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ z ∈ S, 0 ≤ p z)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (b : ℝ) (hb : 0 ≤ f b) (w : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hw : ∀ i < n, 0 ≤ w i) (hX : ∀ i < n, ∀ z ∈ S, X i z ∈ Set.Icc (0:ℝ) 1)
    (hcap : ∀ i < n, ∑ z ∈ S, p z * X i z ≤ 1/7)
    {α s : ℝ} (hm : ∑ z ∈ S, p z ≤ min 1 (11/7*(1-α))) (hα : (1+s)/11 ≤ α) :
    (∑ z ∈ S, p z * f (b + ∑ i ∈ range n, w i * X i z)) ≤
      atom11 s * f b + 1/7 * f (b + ∑ j ∈ range n, w j) := by
  apply (live_increments S p hp f hf hmono b hb w (fun _ => 1/7) X n hw hX hcap
    (hm.trans (atom11_live hα))).trans_eq
  rw [← mul_sum, sum_range_sub (fun i => f (b + ∑ j ∈ range i, w j)), range_zero,
    sum_empty, add_zero]
  ring

end
end OddCoverSpatial

#print axioms OddCoverSpatial.paid_enlargement
#print axioms OddCoverSpatial.live_cap
#print axioms OddCoverSpatial.atom_four
#print axioms OddCoverSpatial.positive_nonneg
#print axioms OddCoverSpatial.positive_total
#print axioms OddCoverSpatial.live_increments
#print axioms OddCoverSpatial.spatial_seven
#print axioms OddCoverSpatial.density_caps
#print axioms OddCoverSpatial.four_labels
#print axioms OddCoverSpatial.paired_rows
#print axioms OddCoverSpatial.atom_seven_two
#print axioms OddCoverSpatial.atom11_bounds
#print axioms OddCoverSpatial.spatial_eleven
