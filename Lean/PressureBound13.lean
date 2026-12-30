import ThreeBound13
import Audit12
import Forms13
import Normalize13

namespace OddCoverTriple
open OddCoverMixed OddCoverLive OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
variable {n : ℕ}

def cfg : Config := plan7 3 le_rfl 0
def seven (d : Table n) := (axis d 0 cfg 2).eraseTarget
def rest (d : Table n) := later7 d cfg

def tailVector (d : Table n) (i : Fin n) : List ℕ :=
  [d i 2, d i 3, d i 4, d i 5, d i 6, d i 7, d i 8]

theorem reg (d : Table n) : Regular (rest d) := by
  intro q h
  refine ⟨correct_later7 d 0 (k:=3) le_rfl 0 0 q h, ?_⟩
  simp only [rest,later7,after11,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨le_max_left _ _,by unfold threshold;split_ifs <;> decide⟩

theorem first_cost (d : Table n) {w : Fin n → ℝ}
    (h : Limited (seven d::rest d) w 1) (e : ℕ) : count7 d w e ≤ 3 := by
  have he := h [e+1,0,0,0,0,0,0]
  norm_num at he
  refine le_trans (le_of_eq ?_) he
  rw [count7,ends7,sum_filter]
  apply sum_congr rfl
  intro i _
  change (if 0 < d i 2 ∧ d i 3 = 0 ∧ d i 4 = 0 ∧ d i 5 = 0 ∧ d i 6 = 0 ∧
    d i 7 = 0 ∧ d i 8 = 0 then if d i 2 = e+1 then w i else 0 else 0) =
      if tailVector d i = [e+1,0,0,0,0,0,0] then w i else 0
  simp only [tailVector,List.cons.injEq,and_true]
  split_ifs <;> first | rfl | omega

def maximum : ℝ := 12974942609 / 15519504000

lemma constant (d : Table n) :
    (next (seven d).p (seven d).c (model (rest d))).eval 1 = maximum := by
  change (next (↑(7:ℕ)) (cap7 3) (step 11 (5/3) (step 13 (3/2) (step 17 (8/5) (step 19 (9/5)
    (step 23 (11/5) (step 29 (7/3) ⟨0,0,0⟩))))))).eval 1 = maximum
  norm_num [Bound.eval, next, step, denom,threshold,maximum,cap7]

def firstPart (d : Table n) (w : Fin n → ℝ) :=
  (∑ e ∈ range (height7 d), geom7 e * max (completed7 d w 0 0 e - 3) 0)/3

theorem price_formula (d : Table n) (w : Fin n → ℝ) :
    explicit7 d w 3 le_rfl 0 0 = firstPart d w +
      ∑ j ∈ (seven d).levels, (seven d).law 1 j *
        charge univ (rest d) ((seven d).accept j w) := by
  have e : gamma7 3 0 0 = 1 := by norm_num [gamma7]
  simp only [explicit7,e,ite_self,one_mul,firstPart,show (6:ℝ)-3 = 3 by norm_num]
  rfl

theorem low_explicit (d : Table n) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : Limited (seven d::rest d) w 1) :
    explicit7 d w 3 le_rfl 0 0 ≤ maximum := by
  have h0 : firstPart d w = 0 := by
    have hz (e : ℕ) : max (completed7 d w 0 0 e - 3) 0 = 0 := by
      apply max_eq_right
      apply sub_nonpos.mpr
      exact max_le (first_cost d h e) (by norm_num [mark7])
    simp [firstPart,hz]
  rw [price_formula,h0,zero_add,← constant d]
  refine le_trans ?_ (future (seven d) (le_max_left _ _) (model (rest d))
    (slope_nn _ (reg d)) (by decide : 0 < 1))
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
    ((seven d).law_nonneg (seven d).total j hj)
  exact price_bound _ (reg d) ((seven d).accept_nn j hw) (Nat.mul_pos Nat.one_pos (Nat.succ_pos _))
    (limited_step h j)

def hits (d t : Table n) (z : Point) (a : List ℕ) :=
  univ.filter (fun i => Anchor d t z.1 z.2 i ∧ tailVector d i = a)

theorem small (d t : Table n) (z : Point) (h : ∀ a, (hits d t z a).card ≤ 3) :
    Limited (seven d::rest d) (weights d t z.1 z.2) 1 := by
  intro a
  have eq : (∑ i, if sig (seven d::rest d) i = a then weights d t z.1 z.2 i else 0) =
      ((hits d t z a).card : ℝ) := by
    rw [show ((hits d t z a).card : ℝ) = ∑ _i ∈ hits d t z a, (1:ℝ) by simp,
      hits, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    change (if tailVector d i = a then weights d t z.1 z.2 i else 0) = _
    by_cases he : tailVector d i = a <;> simp [he, weights]
  rw [eq, Nat.cast_one,mul_one]
  exact_mod_cast h a

theorem cheap_of_three {d t : Table n} {z : Point} (hz : free d t z.1 z.2)
    (h : ∀ a, (hits d t z a).card ≤ 3) : Cheap d t := by
  refine ⟨z,hz,2,0,0,by norm_num,by norm_num,?_⟩
  have e : knob 2 = 3 := by norm_num [knob]
  unfold localPrice
  simp only [e]
  exact lt_of_le_of_lt (low_explicit d (weights_nn d t _ _) (small d t z h)) (by norm_num [maximum])

theorem four_hits {d t : Table n} (H : AllWords d t) (z : Point) (hz : free d t z.1 z.2) :
    ∃ a, 4 ≤ (hits d t z a).card := by
  by_contra! h
  exact cheap_excludes (cheap_of_three (d:=d) (t:=t) (z:=z) hz fun a => Nat.le_of_lt_succ (h a)) H

end
end OddCoverTriple
#print axioms OddCoverTriple.low_explicit
#print axioms OddCoverTriple.cheap_of_three
#print axioms OddCoverTriple.four_hits


/-!
# Weighted surplus beyond three representatives per tail vector

The comparison pays for any additionally active labels at the product of
their exact marginal caps. The contribution of a label is charged only at
its last nonzero tail coordinate.
-/
namespace OddCoverTriple
open OddCoverMixed OddCoverLive OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι]

def weight : List (Axis ι) → ι → ℝ
  | [], _ => 1
  | q::qs, i => q.tail 1 (q.d i) * weight qs i

def extra (qs : List (Axis ι)) (u : ι → ℝ) :=
  ∑ i, if active qs i then weight qs i * u i else 0

def direct (q : Axis ι) (qs : List (Axis ι)) (u : ι → ℝ) :=
  q.c * ∑ i ∈ endpoints q qs univ, u i / (q.p:ℝ)^q.d i

omit [Fintype ι] in
lemma weight_inactive {qs : List (Axis ι)} {i : ι} (h : ¬ active qs i) :
    weight qs i = 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hz : q.d i = 0 := Nat.eq_zero_of_not_pos (fun e => h ⟨q,List.mem_cons_self ..,e⟩)
    have hq : ¬active qs i := fun ⟨r,hr,e⟩ => h ⟨r,List.mem_cons_of_mem _ hr,e⟩
    simp [weight,ih hq,hz,Axis.tail]

lemma accounting (q : Axis ι) (qs : List (Axis ι)) (u : ι → ℝ) :
    direct q qs u + ∑ j ∈ q.levels, q.law 1 j * extra qs (q.accept j u) =
      extra (q::qs) u := by
  unfold direct extra
  simp only [endpoints,sum_filter,mul_sum]
  rw [sum_comm (s:=q.levels),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : active qs i
  · have ha' : active (q::qs) i := by
      obtain ⟨r,hr,h⟩ := ha
      exact ⟨r,List.mem_cons_of_mem _ hr,h⟩
    simp only [ha,ha',not_true_eq_false,and_false,if_false,mul_zero,zero_add,if_true,weight]
    have hh (j : ℕ) :
        q.law 1 j * (weight qs i * q.accept j u i) =
        (if q.d i ≤ j then q.law 1 j else 0) * (weight qs i * u i) := by
      unfold Axis.accept
      split <;> simp
    simp only [hh,← sum_mul,q.marginal 1 (q.d i) (q.hd i),mul_assoc]
  · have ha' : active (q::qs) i ↔ 0 < q.d i := by
      constructor
      · rintro ⟨r,hr,h⟩
        rcases List.mem_cons.mp hr with eq|ht
        · subst r; exact h
        · exact False.elim (ha ⟨r,ht,h⟩)
      · exact fun h => ⟨q,List.mem_cons_self ..,h⟩
    simp only [ha,ha',not_false_eq_true,and_true,if_false,mul_zero,sum_const_zero,add_zero]
    by_cases h : 0 < q.d i
    · rw [if_pos h,if_pos h,weight,weight_inactive ha,Axis.tail,if_pos (q.hd i),if_neg h.ne']
      ring
    · simp [h]

lemma additive_loss (q : Axis ι) (qs : List (Axis ι)) (v u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    q.loss (endpoints q qs univ) (v+u) ≤ q.loss (endpoints q qs univ) v + direct q qs u := by
  have hn : 0 ≤ direct q qs u :=
    mul_nonneg q.hc (sum_nonneg fun i _ => div_nonneg (hu _) (pow_nonneg q.pposR.le _))
  unfold Axis.loss
  apply max_le
  · apply le_trans _ (add_le_add (le_max_left _ _) le_rfl)
    simp only [Axis.budget,Pi.add_apply,add_div,sum_add_distrib,direct]
    exact le_of_eq (by ring)
  · exact add_nonneg (le_max_right _ _) hn

lemma additive_price (qs : List (Axis ι)) (v u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    charge univ qs (v+u) ≤ charge univ qs v + extra qs u := by
  induction qs generalizing v u with
  | nil => simp [charge,extra,active]
  | cons q qs ih =>
    rw [charge,charge,← accounting,add_add_add_comm,← sum_add_distrib]
    refine add_le_add (additive_loss q qs v u hu) (sum_le_sum fun j hj => ?_)
    have he : q.accept j (v+u) = q.accept j v + q.accept j u := by
      funext i
      simp only [Axis.accept,Pi.add_apply]
      split <;> simp
    rw [he,← mul_add]
    exact mul_le_mul_of_nonneg_left (ih _ _ (q.accept_nn j hu)) (q.law_nonneg q.total j hj)

variable {n : ℕ}

lemma sum_count (d : Table n) (v u : Fin n → ℝ) (e : ℕ) :
    count7 d (v+u) e = count7 d v e + count7 d u e := by
  simp only [count7, ← sum_add_distrib,Pi.add_apply]
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma first_surplus (d : Table n) (v u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hl : Limited (seven d::rest d) v 1) :
    firstPart d (v+u) ≤ direct (seven d) (rest d) u := by
  have eq : direct (seven d) (rest d) u = 2 * raw7 d u := by
    change cap7 3 * ∑ i ∈ endpoints (seven d) (rest d) univ, u i / (↑(7:ℕ):ℝ)^d i 2 = _
    have hm : endpoints (seven d) (rest d) univ = ends7 d := by
      ext i
      simp [endpoints,active,rest,later7,after11,seven,axis,Axis.eraseTarget,ends7,
        or_and_right,exists_or]
    rw [hm, show cap7 3 = 2 by norm_num [cap7]]; rfl
  rw [eq,firstPart,div_le_iff₀ (by norm_num : (0:ℝ) < 3),
    show 2*raw7 d u*3 = 6*raw7 d u by ring,raw7_sum]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (by unfold geom7; positivity)
  have nn : 0 ≤ count7 d u e := sum_nonneg fun i _ => by split <;> simp [hu i]
  apply max_le _ nn
  rw [sub_le_iff_le_add,completed7,sum_count]
  exact max_le (by linarith [first_cost d hl e]) (by norm_num [mark7]; linarith)

theorem surplus (d : Table n) (v u : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i)
    (hl : Limited (seven d::rest d) v 1) :
    explicit7 d (v+u) 3 le_rfl 0 0 ≤ maximum + extra (seven d::rest d) u := by
  have hb := low_explicit d hv hl
  rw [price_formula] at hb
  have hn : 0 ≤ firstPart d v := div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (by unfold geom7; positivity) (le_max_right _ _)) (by norm_num)
  have hb' := le_trans (le_add_of_nonneg_left hn) hb
  rw [price_formula,← accounting,← add_assoc,add_comm maximum,add_assoc]
  refine add_le_add (first_surplus d v u hu hl) (le_trans ?_ (add_le_add hb' le_rfl))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have he : (seven d).accept j (v+u) = (seven d).accept j v + (seven d).accept j u := by
    funext i
    simp only [Axis.accept,Pi.add_apply]
    split <;> simp
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (additive_price _ _ _ ((seven d).accept_nn _ hu))
    ((seven d).law_nonneg (seven d).total _ hj)

end
end OddCoverTriple
#print axioms OddCoverTriple.surplus


/-!
# A sufficient condition stated purely in terms of the exponent vectors

Keep at most three labels with each tail. Measure the remaining labels
at the product of their nested caps and their 3,5 anchor area. The test
applies to all placements of the residue classes.
-/
namespace OddCoverTriple
open OddCoverMixed OddCoverLive OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ}

def chargeWeight (d : Table n) (i : Fin n) :=
  if active (seven d::rest d) i then weight (seven d::rest d) i else 0

lemma weight_nn {ι : Type*} (qs : List (Axis ι)) (i : ι) : 0 ≤ weight qs i := by
  induction qs with
  | nil => exact zero_le_one
  | cons q qs ih => exact mul_nonneg (q.tail_nonneg q.total _) ih

lemma cw_nn (d : Table n) (i : Fin n) : 0 ≤ chargeWeight d i :=
  by unfold chargeWeight;split; exact weight_nn _ _;exact le_rfl

def tripleSet (d : Table n) (S : Finset (Fin n)) :=
  ∀ a : List ℕ, (S.filter (fun i => tailVector d i = a)).card ≤ 3

def cutoff : ℝ := 2544561391/15519504000

def remaining (d : Table n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ univ \ S, chargeWeight d i / ((3:ℝ)^d i 0 * (5:ℝ)^d i 1)

def pointExtra (d t : Table n) (S : Finset (Fin n)) (z : Point) : ℝ :=
  ∑ i ∈ univ \ S, chargeWeight d i * weights d t z.1 z.2 i

theorem point_test {d t : Table n} {z : Point} {S : Finset (Fin n)}
    (hf : free d t z.1 z.2) (h : tripleSet d S)
    (hb : pointExtra d t S z < cutoff) : Cheap d t := by
  let w := weights d t z.1 z.2
  let v := fun i => if i ∈ S then w i else 0
  let u := fun i => if i ∈ S then 0 else w i
  have eq : w = v+u := by
    funext i
    by_cases hh : i ∈ S <;> simp [v,u,hh]
  have hw : ∀ i, 0 ≤ w i := weights_nn d t _ _
  have hv : ∀ i, 0 ≤ v i := by intro i; unfold v; split <;> simp [hw i]
  have hu : ∀ i, 0 ≤ u i := by intro i; unfold u; split <;> simp [hw i]
  have hl : Limited (seven d::rest d) v 1 := by
    intro a
    have hh : (∑ i ∈ S.filter (fun i => tailVector d i = a), (1:ℝ)) ≤ 3*(↑(1:ℕ):ℝ) := by
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_one]
      exact_mod_cast h a
    refine le_trans ?_ hh
    rw [sum_filter,← Finset.sum_ite_mem_eq S]
    refine sum_le_sum fun i _ => ?_
    change (if tailVector d i = a then v i else 0) ≤ _
    unfold v w weights
    split_ifs <;> norm_num
  have hh : extra (seven d::rest d) u = pointExtra d t S z := by
    rw [extra,pointExtra,sum_sdiff_eq_sub (subset_univ _),← Finset.sum_ite_mem_eq S,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [chargeWeight,u,w]
    split_ifs <;> ring
  have he : explicit7 d w 3 le_rfl 0 0 < 1 := by
    rw [eq]
    refine lt_of_le_of_lt (surplus d v u hv hu hl) ?_
    rw [hh]
    unfold cutoff at hb
    unfold maximum
    linarith
  refine ⟨z,hf,2,0,0,by norm_num,by norm_num,?_⟩
  have ek : knob 2 = 3 := by norm_num [knob]
  unfold localPrice
  simp only [ek]
  exact he

private def band (p r e t : ℕ) : Finset ℕ :=
  (range (p^r)).filter fun u => u ≡ t [MOD p^e]

private lemma band_card {p r e t : ℕ} (hp : 0 < p) (he : e ≤ r) :
    (band p r e t).card ≤ p^(r-e) := by
  rw [← card_range (p^(r-e))]
  apply card_le_card_of_injOn (fun u => u / p^e)
  · intro u hu
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp _), ← pow_add, Nat.sub_add_cancel he]
    exact mem_range.mp (mem_filter.mp hu).1
  · intro u hu v hv h
    change u ∈ band p r e t at hu
    change v ∈ band p r e t at hv
    have e1 : u % p^e = v % p^e :=
      (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    change u / p^e = v / p^e at h
    exact (Nat.div_add_mod u (p^e)).symm.trans
      ((congrArg₂ (· + ·) (congrArg ((p^e) * ·) h) e1).trans (Nat.div_add_mod _ _))

lemma area_one {a b : ℕ} (d t : Table n) (i : Fin n)
    (ha : d i 0 ≤ a+3) (hb : d i 1 ≤ b+2) :
    (∑ z ∈ cleared a b d t, weights d t z.1 z.2 i) ≤
      (675 * (3^a*5^b):ℝ) / (3^d i 0 * 5^d i 1) := by
  let T := (cleared a b d t).filter (fun z => Anchor d t z.1 z.2 i)
  have hsub : T ⊆ band 3 (a+3) (d i 0) (t i 0) ×ˢ band 5 (b+2) (d i 1) (t i 1) := by
    intro z hz
    obtain ⟨hu,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_cleared.mp hu).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,he.1⟩,mem_filter.mpr ⟨hy,he.2⟩⟩
  have h := card_le_card hsub
  rw [card_product] at h
  have e := h.trans (Nat.mul_le_mul (band_card (by decide) ha) (band_card (by decide) hb))
  have e' : T.card * (3^d i 0 * 5^d i 1) ≤ 675 * (3^a * 5^b) := by
    apply (Nat.mul_le_mul_right _ e).trans_eq
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,
        pow_add,pow_add]
    ring
  simp only [weights,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast e'

lemma area {a b : ℕ} (d t : Table n) (S : Finset (Fin n))
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    (∑ z ∈ cleared a b d t, pointExtra d t S z) ≤
      (675 * (3^a*5^b):ℝ) * remaining d S := by
  unfold pointExtra remaining
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (area_one d t i (ha i) (hb i)) (cw_nn d i)).trans_eq (by ring)

theorem density {d t : Table n} {S : Finset (Fin n)} (hi : Function.Injective d)
    (hn : ∀ i, d i ≠ 0) (h : tripleSet d S) (hb : remaining d S ≤ cutoff/8) : Cheap d t := by
  obtain ⟨a,b,_,ha,hb'⟩ := room (z:=(0,0)) d
  have hcard : (675:ℝ) * (3^a * 5^b) < 8 * (cleared a b d t).card := by
    exact_mod_cast cleared_card a b d t hi hn ha hb'
  by_contra hc
  have step : ∀ z ∈ cleared a b d t, cutoff ≤ pointExtra d t S z := fun z hz =>
    le_of_not_gt (fun he => hc (point_test (z:=z) (mem_cleared.mp hz).2 h he))
  have hu := (sum_le_sum step).trans ((area d t S ha hb').trans
    (mul_le_mul_of_nonneg_left hb (by positivity)))
  rw [sum_const,nsmul_eq_mul] at hu
  unfold cutoff at hu
  linarith

end
end OddCoverTriple
#print axioms OddCoverTriple.point_test
#print axioms OddCoverTriple.density


/-!
# An unconditional obstruction for literal odd covers

The exact global statement about rows is reduced to the nonexistence of
tables without a low point. The price and incidence constraints on any
such table are proved for all finite heights.
-/
namespace OddCoverCheckpoint
open Finset OddCoverBridge OddCoverMixed OddCoverLive OddCoverTriple OddCoverAnalytic
open scoped Classical
noncomputable section
variable {n : ℕ} {d t : Table n}

lemma populated : OddCoverAudit.rows ≠ [] := by
  intro h
  have hc := OddCoverAudit.count
  rw [h] at hc
  contradiction

theorem exact_layouts :
    CoversLayouts OddCoverAudit.rows ↔ LowPointPrinciple :=
  layouts_iff OddCoverAudit.valid populated

def Pass (d : Table n) : Prop :=
  ∃ S, tripleSet d S ∧ remaining d S ≤ cutoff / 8

theorem realize_small (hi : Function.Injective d) (hn : ∀ i, d i ≠ 0)
    (h : Pass d) : Nonempty (Realization OddCoverAudit.rows d t) := by
  obtain ⟨S,ht,hb⟩ := h
  exact (realization_iff hi hn OddCoverAudit.valid populated).mpr (density hi hn ht hb)

theorem obstruction (hi : Function.Injective d) (hn : ∀ i, d i ≠ 0) (h : ¬ Cheap d t) :
    (∀ S, tripleSet d S → cutoff / 8 < remaining d S) ∧
    (∀ z : Point, free d t z.1 z.2 → ∃ a, 4 ≤ (hits d t z a).card) ∧
    ∀ a b s, (∀ i, d i 0 ≤ a+3) → (∀ i, d i 1 ≤ b+2) →
    ∃ F : OddCoverShape.Frame, OddCoverShape.Clean d t F ∧
      (F.active.card = 16 ∨ F.active.card = 17) ∧
      ∀ m : Mix, reserve a b s (OddCoverShape.window a b s d t F) m <
        ∑ z ∈ OddCoverShape.window a b s d t F, marginalBill (normalize m) d t z := by
  refine ⟨fun S ht => lt_of_not_ge (fun hb => h (density hi hn ht hb)), ?_, ?_⟩
  · intro z hz
    by_contra! he
    exact h (cheap_of_three (d:=d) (t:=t) (z:=z) hz (fun a => Nat.le_of_lt_succ (he a)))
  · intro a b s ha hb
    obtain ⟨F,hF,hc,hp⟩ := OddCoverShape.geometry a b s d t hi hn
    refine ⟨F,hF,hc,fun m => ?_⟩
    exact (reserve_lt_bill _ _ _ _ (normalize m) hi h ha hb hp).trans_le
      (sum_le_sum fun z _ => normalize_bound m d t z)

variable {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}

def depths (m : Fin L → ℕ) {r : ℕ} (hr : r ≤ 9) (p : Fin r → ℕ) : Table L :=
  OddCoverBridge.extend hr (fun k j => (m k).factorization (p j))

theorem pressure (c : Cover a m) {r : ℕ}
    (e : (univ.lcm m).primeFactors.card = r) (hr : r ≤ 9) :
    ∃ p : Fin r → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧ p j ≠ 2) ∧
      Set.range p = ↑(univ.lcm m).primeFactors ∧
      ∀ S, tripleSet (depths m hr p) S → cutoff / 8 < remaining (depths m hr p) S := by
  obtain ⟨p,hs,hp,he,hg⟩ := to_grid_exact c e
  obtain ⟨t,hi,hn,h⟩ := compress_exact hr (by decide +kernel : ∀ j, 1 < minimal j)
    (dominates hr hs hp) hg
  exact ⟨p,hs,hp,he,(obstruction hi hn (t:=t) (fun hc => cheap_excludes hc h)).1⟩

theorem rank_ten_of_pass (c : Cover a m)
    (test : ∀ {r : ℕ} (hr : r ≤ 9) (p : Fin r → ℕ), StrictMono p →
      (∀ j, (p j).Prime ∧ p j ≠ 2) → Set.range p = ↑(univ.lcm m).primeFactors →
      Pass (depths m hr p)) :
    10 ≤ (univ.lcm m).primeFactors.card := by
  by_contra! h
  obtain ⟨p,hs,hp,he,hb⟩ := pressure c rfl (by omega)
  obtain ⟨S,ht,hl⟩ := test (by omega) p hs hp he
  exact (not_le_of_gt (hb S ht)) hl

end
end OddCoverCheckpoint
#print axioms OddCoverCheckpoint.exact_layouts
#print axioms OddCoverCheckpoint.realize_small
#print axioms OddCoverCheckpoint.obstruction
#print axioms OddCoverCheckpoint.pressure
#print axioms OddCoverCheckpoint.rank_ten_of_pass
