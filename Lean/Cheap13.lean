import FromRows12

/-!
Structural reduction of the original Realization predicate.
A low point is necessary, independently of the chosen row.
The converse construction is given in Realize13.
-/
namespace OddCoverMixed
open Finset OddCoverLive OddCoverIntegral OddCoverWords
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
variable {n : ℕ} {d t : Table n} {rows : List ℕ}

def localPrice (d t : Table n) (i : Fin 3) (x y : ℝ) (z : Point) :=
  explicit7 d (weights d t z.1 z.2) (knob i) (knob_le i) x y

def Cheap (d t : Table n) : Prop :=
  ∃ z : Point, free d t z.1 z.2 ∧
    ∃ (i : Fin 3) (x y : ℝ), x ≤ 4 ∧ y ≤ 4 ∧ localPrice d t i x y z < 1

theorem cheap_excludes (h : Cheap d t) : ¬ AllWords d t := by
  rintro cover
  obtain ⟨z,hz,i,x,y,hx,hy,hl⟩ := h
  exact (not_le_of_gt hl) ((anchor_price cover _ hz).trans
    (price_le_explicit7 _ _ (knob_lo i) (knob_le i) hx hy))

lemma pay_without_cheap {a b s : ℕ} {U : Finset Point} (h : Prepared d t a b s U)
    (H : ¬ Cheap d t) (m : Mix) {z : Point} (hz : z ∈ U) :
    m.mass z ≤ m.bill d t z + if z ∈ deleted a b s d t then 1 else 0 := by
  by_cases hf : free d t z.1 z.2
  · rw [Mix.bill, if_pos hf]
    apply le_add_of_le_of_nonneg _ (by split <;> norm_num)
    unfold Mix.mass
    apply sum_le_sum
    intro i _
    apply le_mul_of_one_le_right (m.hw z i)
    apply net_ge _ (m.ho i)
    exact le_of_not_gt fun hl => H ⟨z,hf,i,_,_,m.hx z,m.hy z,hl⟩
  · have he : z ∈ deleted a b s d t := by
      by_contra hc
      exact hf (outside h hz hc)
    rw [Mix.bill,if_neg hf,if_pos he,zero_add]
    exact m.hw' z

/-- The three correction amounts per 45-cell are 105/120, 65/120 and 41/120. -/
theorem reserve_lt_bill (a b s : ℕ) (U : Finset Point) (m : Mix)
    (hi : Function.Injective d) (H : ¬ Cheap d t)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : Prepared d t a b s U) :
    (∑ z ∈ U, m.mass z) - (cost s : ℝ) * (3^a * 5^b) / 8 <
      ∑ z ∈ U, m.bill d t z := by
  have aux := sum_le_sum (s := U) fun z hz => pay_without_cheap h H m hz
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at aux
  have hsub : U.filter (fun z => z ∈ deleted a b s d t) ⊆ deleted a b s d t :=
    fun _ hz => (mem_filter.mp hz).2
  have ht := lt_of_le_of_lt (Nat.mul_le_mul_left 8 (card_le_card hsub)) (budget a b s d t hi ha hb)
  have ht' : (8:ℝ)*((U.filter fun z => z ∈ deleted a b s d t).card : ℝ) <
      (cost s : ℝ)*(3^a * 5^b) := by exact_mod_cast ht
  linarith

def reserve (a b s : ℕ) (U : Finset Point) (m : Mix) :=
  (∑ z ∈ U, m.mass z) - (cost s : ℝ) * (3^a * 5^b) / 8

lemma cheap_of_estimate {a b s : ℕ} {U : Finset Point} {m : Mix}
    (hi : Function.Injective d)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : Prepared d t a b s U)
    (e : (∑ z ∈ U, m.bill d t z) ≤ reserve a b s U m) : Cheap d t := by
  by_contra H
  exact (not_le_of_gt (reserve_lt_bill a b s U m hi H ha hb h)) e

theorem cheap_of_realization (hi : Function.Injective d)
    (hr : rows.all (check 140) = true) (R : Realization rows d t) : Cheap d t := by
  have hd := List.all_eq_true.mp hr _ R.belongs
  apply cheap_of_estimate (m:=R.m) hi R.ha R.hb R.ready
  exact R.upper.trans ((sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (compare hd i).le (R.nonneg i))).trans R.lower)

lemma strong_offset {c : ℝ} (h : c < 1) (T : ℝ) :
    ∃ off : ℝ, off < 1 ∧ net c off + T ≤ 0 := by
  let u := (1-c)/(1+|T|)
  have hp : 0 < 1+|T| := by positivity
  have hu : 0 < u := div_pos (by linarith) hp
  refine ⟨1-u,by linarith,?_⟩
  have he : u * (1+|T|) = 1-c := div_mul_cancel₀ _ hp.ne'
  have hn : net c (1-u) = -|T| := by
    unfold net
    rw [div_eq_iff (by linarith : (1:ℝ)-(1-u) ≠ 0)]
    linarith
  rw [hn]
  linarith [le_abs_self T]

def chooseMix (z : Point) (i j : Fin 3) (x y r : ℝ)
    (hx : x ≤ 4) (hy : y ≤ 4) (hr : r < 1) : Mix where
  wt w k := if k = (if w = z then i else j) then 1 else 0
  off k := if k = i then r else 0
  x _ := x
  y _ := y
  hw := by intros; split_ifs <;> norm_num
  hw' := by intro w; simp
  ho := by intro k; split <;> first | exact hr | norm_num
  hx _ := hx
  hy _ := hy

lemma choose_mass (z w : Point) (i j : Fin 3) (x y r : ℝ)
    (hx : x ≤ 4) (hy : y ≤ 4) (hr : r < 1) :
    (chooseMix z i j x y r hx hy hr).mass w = 1 := by
  simp [Mix.mass,chooseMix]

lemma low_mix {U : Finset Point} {z : Point} {i : Fin 3} {x y : ℝ}
    (hz : z ∈ U) (hf : ∀ w ∈ U, free d t w.1 w.2)
    (hx : x ≤ 4) (hy : y ≤ 4) (h : localPrice d t i x y z < 1) :
    ∃ m : Mix, (∀ w, m.mass w = 1) ∧ ∑ w ∈ U, m.bill d t w ≤ 0 := by
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by unfold j; split <;> omega
  obtain ⟨r,hr,hs⟩ := strong_offset h (∑ w ∈ U.erase z, localPrice d t j x y w)
  let m := chooseMix z i j x y r hx hy hr
  refine ⟨m, fun w => choose_mass z w i j x y r hx hy hr, ?_⟩
  have ez : m.bill d t z = net (localPrice d t i x y z) r := by
    rw [Mix.bill, if_pos (hf _ hz)]
    simp [m, chooseMix, localPrice, ite_mul]
  have rest : (∑ w ∈ U.erase z, m.bill d t w) = ∑ w ∈ U.erase z, localPrice d t j x y w := by
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨hne,hw'⟩ := mem_erase.mp hw
    rw [Mix.bill, if_pos (hf _ hw')]
    simp [m, chooseMix, localPrice, hne, hji, ite_mul,net]
  rw [← add_sum_erase U (fun w => m.bill d t w) hz, ez, rest]
  exact hs

end
end OddCoverMixed
#print axioms OddCoverMixed.cheap_of_realization
#print axioms OddCoverMixed.low_mix
