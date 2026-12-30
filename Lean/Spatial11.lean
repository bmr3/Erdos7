import Cascade11
namespace OddCoverLive
open Finset OddCoverSpatial
open scoped Classical
noncomputable section
variable {ι : Type*}

lemma compare_first (S : Finset ι) (p q : Axis ι) (qs : List (Axis ι))
    (U : Finset ℕ) (hsub : U ⊆ p.words)
    {a b t : ℝ} (ha : 0 ≤ a) (hd : a ≤ p.c/p.size)
    (hm : (∑ _z ∈ U, a) ≤ b) (ht : q.c/q.p ≤ t) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ z ∈ U, a * first S q qs (p.actual z w) t) ≤
      ∑ k ∈ p.levels, p.law b k * first S q qs (p.accept k w) t := by
  simp only [first, mul_add, sum_add_distrib]
  apply add_le_add (p.compare_loss q _ U hsub ha hd hm hw)
  rw [swapSum U q.levels (fun _ => a) (q.law t)
    (fun z j => charge S qs (q.accept j (p.actual z w))),
    swapSum p.levels q.levels (p.law b) (q.law t)
    (fun k j => charge S qs (q.accept j (p.accept k w)))]
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (q.law_nonneg ht j hj)
  simp only [p.switch, p.switch']
  exact compare_charge S p qs U hsub ha hd hm (q.accept_nn j hw)

def two (S : Finset ι) (p q : Axis ι) (qs : List (Axis ι)) (w : ι → ℝ) (b t : ℝ) :=
  p.loss (endpoints p (q::qs) S) w +
    ∑ k ∈ p.levels, p.law b k * first S q qs (p.accept k w) t

theorem two_discounts {S : Finset ι} {p q : Axis ι} {qs : List (Axis ι)}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : Covers S (p::q::qs) w)
    {b t : ℝ} (hb : p.c/p.p ≤ b) (ht : q.c/q.p ≤ t)
    (hl : 1 - p.loss (endpoints p (q::qs) S) w ≤ b)
    (hm : ∀ z ∈ p.good (endpoints p (q::qs) S) w,
      1 - q.loss (endpoints q qs S) (p.actual z w) ≤ t) :
    1 ≤ two S p q qs w b t := by
  let L := endpoints p (q::qs) S
  obtain ⟨a, ha, hd, hc1, hmass⟩ := p.survive L w hw hb hl
  apply le_trans hc1
  apply add_le_add le_rfl
  apply le_trans _ (compare_first S p q qs (p.good L w) (filter_subset _ _) ha hd hmass ht hw)
  apply sum_le_sum
  intro z hz
  exact le_mul_of_one_le_right ha
    (discounted (p.actual_nn z hw) (slice hc z hz) ht (hm z hz))

def B7 (x y : ℝ) : ℝ := (154 - max 0 (42*x+6*y-49))/196 + 3/14
def B11 (s : ℝ) : ℝ := atom11 s + 1/7

lemma Axis.room (q : Axis ι) (L : Finset ι) (w : ι → ℝ) :
    1 - q.loss L w ≤ min 1 (q.c*(1 - q.budget L w)) := by
  apply le_min (sub_le_self _ (le_max_right _ _))
  linarith [le_max_left (1-q.c+q.c*q.budget L w) (0:ℝ)]

lemma seven_bounds {p : Axis ι} {L : Finset ι} {w : ι → ℝ}
    (hp : p.p = 7) (hp' : p.c = 3/2)
    {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4)
    (h7 : 1/6 + x/7 + y/49 ≤ p.budget L w) :
    p.c/p.p ≤ B7 x y ∧ 1 - p.loss L w ≤ B7 x y := by
  rw [B7, ← atom_seven_two hx hy, hp, hp']
  constructor
  · norm_num; linarith [atom_nonneg (x+y/7)]
  · apply (p.room L w).trans
    rw [hp', ← cap_zero]
    exact live_cap (by linarith)

lemma eleven_bounds {q : Axis ι} {L : Finset ι} {w : ι → ℝ}
    (hq : q.p = 11) (hq' : q.c = 11/7)
    {s : ℝ} (hs : s ≤ 5)
    (h11 : (1+s)/11 ≤ q.budget L w) :
    q.c/q.p ≤ B11 s ∧ 1 - q.loss L w ≤ B11 s := by
  rw [B11, hq, hq']
  constructor
  · norm_num; linarith [(atom11_bounds hs).1]
  · apply (q.room L w).trans
    rw [hq']
    exact atom11_live h11

def blind (p : Axis ι) (w : ι → ℝ) (i : ι) :=
  if p.d i = 0 ∧ p.r i = 0 then w i else 0

lemma blind_le (p q : Axis ι) (L : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (z : ℕ) :
    q.budget L (blind p w) ≤ q.budget L (p.actual z w) := by
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold blind
  split
  next h => simp [Axis.actual, Axis.Hit, h.1, h.2,Nat.mod_one]
  next => exact p.actual_nn z hw i

theorem seven {S : Finset ι} {p : Axis ι} {qs : List (Axis ι)}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : Covers S (p::qs) w)
    (hp : p.p = 7) (hp' : p.c = 3/2)
    {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4)
    (h7 : 1/6 + x/7 + y/49 ≤ p.budget (endpoints p qs S) w) :
    1 ≤ first S p qs w (B7 x y) := by
  obtain ⟨hb,hl⟩ := seven_bounds hp hp' hx hy h7
  exact discounted hw hc hb hl

theorem seven_eleven {S : Finset ι} {p q : Axis ι} {qs : List (Axis ι)}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : Covers S (p::q::qs) w)
    (hp : p.p = 7) (hp' : p.c = 3/2) (hq : q.p = 11) (hq' : q.c = 11/7)
    {x y s : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) (hs : s ≤ 5)
    (h7 : 1/6 + x/7 + y/49 ≤ p.budget (endpoints p (q::qs) S) w)
    (h11 : (1+s)/11 ≤ q.budget (endpoints q qs S) (blind p w)) :
    1 ≤ two S p q qs w (B7 x y) (B11 s) := by
  obtain ⟨hb,hl⟩ := seven_bounds hp hp' hx hy h7
  refine two_discounts hw hc hb (eleven_bounds hq hq' hs h11).1 hl (fun z _ => ?_)
  exact (eleven_bounds hq hq' hs (h11.trans (blind_le p q _ hw z))).2

lemma zero_seven {p : Axis ι} (hp : p.p = 7) (hc : p.c = 3/2) (hH : 1 ≤ p.H)
    (x y : ℝ) :
    p.law (B7 x y) 0 = (154 - max 0 (42*x+6*y-49))/196 := by
  simp [Axis.law,Axis.tail,B7,hp,hc,hH]
  ring

lemma zero_eleven {q : Axis ι} (hq : q.p = 11) (hc : q.c = 11/7) (hH : 1 ≤ q.H)
    (s : ℝ) : q.law (B11 s) 0 = (6 - max 0 (s-3))/7 := by
  simp [Axis.law,Axis.tail,B11,atom11,hq,hc,hH]
  ring

lemma positives_unchanged (q : Axis ι) (b : ℝ) {j : ℕ} (hj : 0 < j) :
    q.law b j = q.law 1 j := by
  simp [Axis.law,Axis.tail,hj.ne']

end
end OddCoverLive
#print axioms OddCoverLive.seven
#print axioms OddCoverLive.seven_eleven
#print axioms OddCoverLive.zero_seven
#print axioms OddCoverLive.zero_eleven
