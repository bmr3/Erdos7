import Base13

/-! The three exact, layout-independent offsets used for normalization
are strictly less than one. The cruder bounds in this proof are never
substituted into the price table. -/
namespace OddCoverAnalytic
open Finset OddCoverLive OddCoverSplit OddCoverMixed
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*}

def Line (f : ℕ → ℝ) (a b : ℝ) := ∀ m : ℕ, 0 < m → f m ≤ a*m+b

lemma slope_bound {f : ℕ → ℝ} {a b : ℝ} (hf : Stable f) (hl : Line f a b)
    (m : ℕ) (hm : 0 < m) : f (m*18)-f (m*17) ≤ a*m := by
  obtain ⟨x,y,_,hx⟩ := hf.2
  have hxy : x ≤ a := by
    by_contra! h
    obtain ⟨r,hr⟩ := exists_nat_gt ((b-y)/(x-a))
    have hr' : (b-y)/(x-a) < ((r+16:ℕ):ℝ) :=
      hr.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _))
    rw [div_lt_iff₀ (sub_pos.mpr h)] at hr'
    have ht := hl (r+16) (by omega)
    rw [hx _ (by omega)] at ht
    linarith
  have h (i : ℕ) (hi : 16 ≤ i) : 16 ≤ m*i := hi.trans (Nat.le_mul_of_pos_left i hm)
  rw [hx _ (h 18 (by decide)), hx _ (h 17 (by decide))]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg (α:=ℝ) m)]

lemma ordinary_line (q : Axis ι) {f : ℕ → ℝ} {a b : ℝ} (hf : Stable f) (hl : Line f a b) :
    Line (ordinary q f) (a*(1+q.c/((q.p:ℝ)-1))) b := by
  intro m hm
  let g (j : ℕ) : ℝ := a*((m*(j+1):ℕ):ℝ)+b
  have eq (j : ℕ) (hj : j ∈ range 16) :
      (q.c/(q.p:ℝ)^(j+1)) * (g (j+1)-g j) = adj q j * (a*m) - adj q (j+1)*(a*m) := by
    rw [← sub_mul,adj_diff]
    unfold g
    push_cast
    ring
  have he : (∑ j ∈ (trunc q).levels, (trunc q).law 1 j * f (m*(j+1))) ≤
      ∑ j ∈ (trunc q).levels, (trunc q).law 1 j * g j :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hl _ (Nat.mul_pos hm (Nat.succ_pos _))) ((trunc q).law_nonneg (trunc q).total j hj)
  refine le_trans (add_le_add he (mul_le_mul_of_nonneg_left (slope_bound hf hl m hm)
    (adj_nn q 16))) ?_
  rw [by_parts]
  change (g 0 + ∑ j ∈ range 16, q.c/(q.p:ℝ)^(j+1)*(g (j+1)-g j)) + _ ≤ _
  rw [sum_congr rfl eq, sum_range_sub' (fun j => adj q j * (a*m))]
  simp only [g, zero_add, mul_one, adj, pow_zero, one_mul]
  exact le_of_eq (by ring)

def major : List (ℕ × ℝ) → ℝ × ℝ
  | [] => (0,0)
  | (p,c)::qs =>
    let d := denom p (threshold p)
    (1/d+(major qs).1*(1+c/((p:ℝ)-1)),(major qs).2-1/d)

lemma positive_threshold (p : ℕ) : 1 ≤ threshold p := by
  unfold threshold
  split_ifs <;> decide

lemma major_line (qs : List (Axis ι)) (hc : ∀ q ∈ qs, Correct q (threshold q.p)) :
    Line (charges (profile qs)) (major (profile qs)).1 (major (profile qs)).2 := by
  induction qs with
  | nil =>
    intro m _
    change (0:ℝ) ≤ 0*m+0
    simp
  | cons q qs ih =>
    have hd := (hc q (List.mem_cons_self ..)).2.1
    have ht : ∀ r ∈ qs, Correct r (threshold r.p) :=
      fun r hr => hc r (List.mem_cons_of_mem _ hr)
    have ho := ordinary_line q (stable_charges qs ht) (ih ht)
    intro m hm
    rw [charges_cons]
    have h : excess (threshold q.p) m ≤ (m:ℝ)-1 := by
      rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hm]
      have ht' := positive_threshold q.p
      exact Nat.cast_le.mpr (by omega : m-threshold q.p ≤ m-1)
    apply le_trans (add_le_add (div_le_div_of_nonneg_right h hd.le) (ho m hm))
    let d := denom q.p (threshold q.p)
    let m' := major (profile qs)
    change ((m:ℝ)-1)/d + (m'.1 * (1 + q.c / ((q.p:ℝ)-1)) * m + m'.2) ≤
      (1/d + m'.1 * (1 + q.c / ((q.p:ℝ)-1))) * m + (m'.2 - 1/d)
    exact le_of_eq (by ring)

theorem universal_small (i : Fin 3) : universal (knob i) < 1 := by
  let C := plan7 (knob i) (knob_le i) 0
  let p := (axis (0 : Table 0) 0 C 2).eraseTarget
  let qs := later7 (0 : Table 0) C
  have hc : ∀ q ∈ qs, Correct q (threshold q.p) := correct_later7 _ 0 (knob_le i) 0 0
  have h := ordinary_line p (stable_charges qs hc) (major_line qs hc) 1 (by decide)
  have eq : ordinary p (charges (profile qs)) 1 = universal (knob i) := by rfl
  rw [eq] at h
  apply lt_of_le_of_lt h
  let D : List (ℕ × ℝ) := [(11,5/3),(13,3/2),(17,8/5),(19,9/5),(23,11/5),(29,7/3)]
  change (major D).1 * (1 + cap7 (knob i) / ((7:ℝ)-1)) * (↑(1:ℕ) : ℝ) + (major D).2 < 1
  have H : major D = ((57121:ℝ)/64000, -(27:ℝ)/40) := by norm_num [D,major,threshold,denom]
  rw [H]
  fin_cases i <;> norm_num [cap7,knob]

/-- Replace the offsets with the common geometric constants. -/
def normalize (m : Mix) : Mix :=
  { m with off := fun i => universal (knob i), ho := universal_small }

variable {n : ℕ}

theorem normalize_bound (m : Mix) (d t : Table n) (z : Point) :
    (normalize m).bill d t z ≤ marginalBill (normalize m) d t z :=
  bill_le_universal _ _ _ _ (fun _ => le_rfl)

theorem normalized_plane (a b s : ℕ) (U : Finset Point) (m : Mix)
    {d t : Table n} (hi : Function.Injective d) (H : AllWords d t)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : Prepared d t a b s U) :
    (∑ z ∈ U, m.mass z) - (cost s : ℝ) * (3^a * 5^b) / 8 <
      ∑ z ∈ U, marginalBill (normalize m) d t z :=
  plane_marginal a b s U (normalize m) hi H ha hb h (fun _ => le_rfl)

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.universal_small
#print axioms OddCoverAnalytic.normalize_bound
#print axioms OddCoverAnalytic.normalized_plane
