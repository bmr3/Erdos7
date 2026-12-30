import Necessary11

/-!
# Uniform spatial discount on the seven-coordinate

The cap parameter can range over the whole real interval [1,3]. The
comparison starts with the finite prefix laws of Spatial11. Later claims
about which incidence counts are feasible remain separate.
-/
namespace OddCoverLive
open Finset OddCoverBridge
open scoped Classical
noncomputable section
variable {ι : Type*}

def cap7 (k : ℝ) : ℝ := 6/(6-k)
def floor7 (x y : ℝ) : ℝ := 1/6+x/7+y/49
def gamma7 (k x y : ℝ) : ℝ :=
  (49*(6-k)-42 - max 0 (42*x+6*y+49*(1-k)))/(49*(6-k)-42)

def live7 (k x y : ℝ) : ℝ := min 1 (cap7 k * (1 - floor7 x y))

lemma cap7_bounds {k : ℝ} (hk : k ≤ 3) : 0 ≤ cap7 k ∧ cap7 k ≤ 7 := by
  unfold cap7
  have h : 0 < 6 - k := by linarith
  exact ⟨by positivity, (div_le_iff₀ h).mpr (by linarith)⟩

lemma gamma7_bounds {k x y : ℝ} (hk : k ≤ 3) (hx : x ≤ 4) (hy : y ≤ 4) :
    0 ≤ gamma7 k x y ∧ gamma7 k x y ≤ 1 := by
  have h : 0 < 49*(6-k)-42 := by linarith
  unfold gamma7
  constructor
  · exact div_nonneg (sub_nonneg.mpr (max_le h.le (by linarith))) h.le
  · rw [div_le_iff₀ h, one_mul]
    exact sub_le_self _ (le_max_left _ _)

lemma live7_eq {k : ℝ} (hk : k ≤ 3) (x y : ℝ) :
    live7 k x y = cap7 k/7 + (1-cap7 k/7) * gamma7 k x y := by
  have h : 0 < 6 - k := by linarith
  have h' : 0 < 49*(6-k)-42 := by linarith
  have u : 1 - cap7 k * (1 - floor7 x y) =
      (42*x+6*y+49*(1-k))/(49*(6-k)) := by
    unfold cap7 floor7
    field_simp
    ring
  have t : live7 k x y = 1 - max 0 (42*x+6*y+49*(1-k))/(49*(6-k)) := by
    unfold live7
    rw [← max_div_div_right (by positivity : 0 ≤ 49*(6-k)), zero_div, ← u]
    rcases le_total 1 (cap7 k * (1 - floor7 x y)) with hv|hv
    · rw [min_eq_left hv, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hv, max_eq_right (by linarith)]; ring
  rw [t]
  unfold gamma7 cap7
  field_simp
  ring

lemma seven_bounds_uniform {p : Axis ι} {L : Finset ι} {w : ι → ℝ}
    {k x y : ℝ} (hp : p.p = 7) (hc : p.c = cap7 k)
    (hk : k ≤ 3) (hx : x ≤ 4) (hy : y ≤ 4) (h7 : floor7 x y ≤ p.budget L w) :
    p.c/p.p ≤ live7 k x y ∧ 1 - p.loss L w ≤ live7 k x y := by
  constructor
  · rw [hp,hc,live7_eq hk,Nat.cast_ofNat]
    apply le_add_of_nonneg_right
    exact mul_nonneg (by linarith [(cap7_bounds hk).2]) (gamma7_bounds hk hx hy).1
  · apply (p.room L w).trans
    unfold live7
    rw [← hc]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left h7 _) p.hc)

theorem seven_uniform {S : Finset ι} {p : Axis ι} {qs : List (Axis ι)}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : Covers S (p::qs) w)
    {k x y : ℝ} (hp : p.p = 7) (hc : p.c = cap7 k)
    (hk : k ≤ 3) (hx : x ≤ 4) (hy : y ≤ 4)
    (h7 : floor7 x y ≤ p.budget (endpoints p qs S) w) :
    1 ≤ first S p qs w (live7 k x y) := by
  obtain ⟨hb,hl⟩ := seven_bounds_uniform hp hc hk hx hy h7
  exact discounted hw h hb hl

theorem law_seven_uniform {p : Axis ι} {k : ℝ} (hp : p.p = 7) (hc : p.c = cap7 k)
    (hk : k ≤ 3) (hH : 1 ≤ p.H) (x y : ℝ) (j : ℕ) :
    p.law (live7 k x y) j = (if j = 0 then gamma7 k x y else 1) * p.law 1 j := by
  by_cases hj : j = 0
  · subst j
    simp [Axis.law, Axis.tail, hp, hc, hH, live7_eq hk]
    ring
  · rw [if_neg hj, one_mul]
    exact positives_unchanged _ _ (Nat.pos_of_ne_zero hj)

lemma Axis.law_mono (p : Axis ι) {b b' : ℝ} (h : b ≤ b') (j : ℕ) :
    p.law b j ≤ p.law b' j := by
  by_cases hj : j = 0
  · subst j
    simp [Axis.law, Axis.tail, h]
  · rw [positives_unchanged _ b (Nat.pos_of_ne_zero hj),
      positives_unchanged _ b' (Nat.pos_of_ne_zero hj)]

lemma charge_nn12 (S : Finset ι) (qs : List (Axis ι)) (w : ι → ℝ) :
    0 ≤ charge S qs w := by
  induction qs generalizing w with
  | nil => simp [charge]
  | cons q qs ih =>
    rw [charge]
    exact add_nonneg (le_max_right _ _) (sum_nonneg fun j hj =>
      mul_nonneg (q.law_nonneg q.total j hj) (ih _))

lemma Axis.retained_le (p : Axis ι) (E : Finset ι) (w : ι → ℝ) :
    p.retained E w ≤ 1 :=
  max_le p.total (sub_le_self _ (le_max_right _ _))

lemma score_le_first12 (S : Finset ι) (p q : Axis ι) (qs : List (Axis ι))
    (w : ι → ℝ) {b : ℝ} (hb : p.retained (endpoints p (q :: qs) S) w ≤ b) :
    score S p q qs w ≤ first S p (q :: qs) w b := by
  unfold score two first
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  apply mul_le_mul (p.law_mono hb j) _
  · exact add_nonneg (le_max_right _ _) (sum_nonneg fun l hl =>
      mul_nonneg (q.law_nonneg (le_max_left _ _) l hl) (charge_nn12 _ _ _))
  · exact p.law_nonneg ((le_max_left _ _).trans hb) j hj
  · rw [charge]
    apply add_le_add le_rfl
    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
      (q.law_mono (q.retained_le _ _) l) (charge_nn12 _ _ _)

variable {L : ℕ}

def plan7 (k : ℝ) (hk : k ≤ 3) (extra : ℝ) : Config where
  c := ![1,1,cap7 k,5/3,3/2,8/5,9/5,11/5,7/3]
  pad := fun j => if j = 2 then max 0 extra else 0
  hc := by
    have h := (cap7_bounds hk).1
    intro j
    fin_cases j <;> norm_num [h]
  hc' := by
    have h := (cap7_bounds hk).2
    intro j
    fin_cases j <;> norm_num [minimal, model, h]
  hpad := by
    intro j
    split
    · exact le_max_left _ _
    · exact le_rfl

/-- The contribution with largest prime 7, without any fictitious labels. -/
def raw7 (d : Table L) (w : Fin L → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => 0 < d i 2 ∧ d i 3 = 0 ∧ d i 4 = 0 ∧ d i 5 = 0 ∧
    d i 6 = 0 ∧ d i 7 = 0 ∧ d i 8 = 0), w i/(7:ℝ)^(d i 2)

def padded7 (d : Table L) (w : Fin L → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :=
  plan7 k hk (floor7 x y - raw7 d w)

def later7 (d : Table L) (C : Config) :=
  (axis d 0 C 3).eraseTarget :: (after11 d 0 C).map Axis.eraseTarget

lemma budget_eq7 (d : Table L) (w : Fin L → ℝ) (C : Config) :
    (axis d 0 C 2).eraseTarget.budget
      (endpoints (axis d 0 C 2).eraseTarget (later7 d C) univ) w =
      C.pad 2 + raw7 d w := by
  unfold Axis.budget raw7
  congr 1
  apply sum_congr
  · ext i
    simp [endpoints, active, later7, after11, or_and_right, exists_or, Axis.eraseTarget,
      axis]
  · intro i _
    change w i / (minimal 2 : ℝ)^(d i 2) = _
    rw [show minimal 2 = 7 from rfl, Nat.cast_ofNat]

lemma budget_padded7 (d : Table L) (w : Fin L → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :
    let C := padded7 d w k hk x y
    let p := (axis d 0 C 2).eraseTarget
    p.budget (endpoints p (later7 d C) univ) w = max (raw7 d w) (floor7 x y) := by
  dsimp only
  rw [budget_eq7]
  change max (0:ℝ) (floor7 x y - raw7 d w) + raw7 d w = _
  rw [← max_add_add_right]
  simp

def shifted7 (d : Table L) (w : Fin L → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :=
  let C := padded7 d w k hk x y
  first univ (axis d 0 C 2).eraseTarget (later7 d C) w (live7 k x y)

/-- A pointwise upper bound for the live two-axis price, after padding
only the first axis. Positive levels keep their original mass. -/
theorem price_le_shifted7 (d : Table L) (w : Fin L → ℝ)
    (k : ℝ) (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    price d (padded7 d w k hk x y) w ≤ shifted7 d w k hk x y := by
  let C := padded7 d w k hk x y
  let p := (axis d 0 C 2).eraseTarget
  have h7 : floor7 x y ≤ p.budget (endpoints p (later7 d C) univ) w := by
    rw [show p.budget (endpoints p (later7 d C) univ) w =
      max (raw7 d w) (floor7 x y) from budget_padded7 d w k hk x y]
    exact le_max_right _ _
  obtain ⟨hb,hl⟩ := seven_bounds_uniform (p:=p) rfl rfl hk hx hy h7
  exact score_le_first12 _ _ _ _ _ (max_le hb hl)

theorem anchor_discount7 {d t : Table L} (h : AllWords d t) {u v : ℕ} (hf : free d t u v)
    (k : ℝ) (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    1 ≤ shifted7 d (weights d t u v) k hk x y :=
  (anchor_price h _ hf).trans (price_le_shifted7 _ _ k hk hx hy)

theorem residual_discount7 {d : Table L} {a b : Fin L → ℕ} (h : Residual d a b)
    {u v : ℕ} (hf : free d (layout a b) u v)
    (k : ℝ) (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    1 ≤ shifted7 d (weights d (layout a b) u v) k hk x y :=
  (h.2.2.2 u v hf _).trans (price_le_shifted7 _ _ k hk hx hy)

end
end OddCoverLive
#print axioms OddCoverLive.seven_uniform
#print axioms OddCoverLive.law_seven_uniform
#print axioms OddCoverLive.score_le_first12
#print axioms OddCoverLive.budget_padded7
#print axioms OddCoverLive.price_le_shifted7
#print axioms OddCoverLive.anchor_discount7
#print axioms OddCoverLive.residual_discount7
