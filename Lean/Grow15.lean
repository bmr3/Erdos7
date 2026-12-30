import Embedding15
import Affine15

/-! Increase the geometric law cutoffs of the true variable computation.
The available labels and their depths are held fixed. This makes it
possible to use nonterminal probabilities on every short product. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {ι : Type*}

def grow (N : ℕ) (q : Axis ι) : Axis ι :=
  { q with H := max N q.H, hd := fun i => (q.hd i).trans (le_max_right _ _) }

lemma grow_caps (N : ℕ) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p)) :
    ∀ q ∈ qs.map (grow N), Correct q (threshold q.p) := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact caps q hq

lemma grow_endpoints (N : ℕ) (q : Axis ι) (qs : List (Axis ι)) (S : Finset ι) :
    endpoints (grow N q) (qs.map (grow N)) S = endpoints q qs S := by
  ext i
  have he : active (qs.map (grow N)) i ↔ active qs i := by
    constructor
    · rintro ⟨r,hr,he⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact ⟨p,hp,he⟩
    · rintro ⟨r,hr,he⟩
      exact ⟨grow N r,List.mem_map_of_mem hr,he⟩
  simp only [endpoints,mem_filter,he]
  rfl

theorem grow_law (N : ℕ) (q : Axis ι) (f : ℕ → ℝ) (hf : Monotone f) :
    (∑ j ∈ q.levels, q.law 1 j * f j) ≤
      ∑ j ∈ (grow N q).levels, (grow N q).law 1 j * f j := by
  rw [by_parts,by_parts]
  have hH : q.H ≤ (grow N q).H := le_max_right _ _
  refine add_le_add le_rfl ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hH) (fun j _ _ =>
    mul_nonneg (div_nonneg q.hc (pow_nonneg q.pposR.le _))
      (sub_nonneg.mpr (hf (Nat.le_succ j))))

theorem grow_stage (N : ℕ) (q : Axis ι) (L : Finset ι) {m k : ℕ} (hm : 0 < m)
    (b : ι → ℕ) (w : ι → ℝ) (hc : Correct q k) :
    variableStage q L k m b w ≤ variableStage (grow N q) L k m b w := by
  have hH : q.H ≤ (grow N q).H := le_max_right _ _
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (range_mono hH) (fun j _ _ =>
      mul_nonneg (geom_nonneg q j) (variableEntry_nonneg _ hm _))) hc.2.1.le

theorem grow_marginal (N : ℕ) (S : Finset ι) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p))
    {m : ℕ} (hm : 0 < m) (b : ι → ℕ) (w : ι → ℝ) :
    marginal S qs m b w ≤ marginal S (qs.map (grow N)) m b w := by
  induction qs generalizing m b w with
  | nil => simp [marginal]
  | cons q qs ih =>
    rw [List.map_cons,marginal,marginal,grow_endpoints]
    have hc : ∀ r ∈ qs, Correct r (threshold r.p) :=
      fun r hr => caps r (List.mem_cons_of_mem _ hr)
    refine add_le_add (grow_stage _ _ _ hm _ _ (caps q (List.mem_cons_self ..))) ?_
    refine le_trans (grow_law N q _ (marginal_step S q qs hc hm b w)) ?_
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ih hc
      (Nat.mul_pos hm (Nat.succ_pos j)) (extend q j b) (q.accept j w))
      ((grow N q).law_nonneg (grow N q).total j hj)

theorem grow_discount (N : ℕ) (S : Finset ι) (p : Axis ι) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p)) (w : ι → ℝ)
    {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    (∑ j ∈ p.levels, ((if j = 0 then γ else 1) * p.law 1 j) *
      marginal S qs (j+1) p.d (p.accept j w)) ≤
    ∑ j ∈ (grow N p).levels, ((if j = 0 then γ else 1) * (grow N p).law 1 j) *
      marginal S (qs.map (grow N)) (j+1) p.d (p.accept j w) := by
  let g := fun j => marginal S qs (j+1) p.d (p.accept j w)
  have h : Monotone g := by
    have u := marginal_step S p qs caps (by decide : 0 < 1) (fun _ => 0) w
    have E (j : ℕ) : extend p j (fun _ => 0) = p.d := by funext i; simp [extend]
    simpa only [E,one_mul,g] using u
  let f := fun j : ℕ => if j = 0 then γ else 1
  have hfn (j : ℕ) : 0 ≤ f j := by unfold f; split; exact hg; exact zero_le_one
  have hfm : Monotone f := by
    intro i j hij
    unfold f
    split_ifs <;> first | exact le_rfl | exact hu | omega
  have hgn (j : ℕ) : 0 ≤ g j := marginal_nn S qs caps (Nat.succ_pos _) _ _
  have he := grow_law N p (fun j => f j * g j) (fun i j hij =>
    mul_le_mul (hfm hij) (h hij) (hgn i) (hfn j))
  simp only [← mul_assoc] at he
  calc
    _ = ∑ j ∈ p.levels, p.law 1 j * f j * g j :=
      sum_congr rfl fun j _ => by rw [mul_comm (p.law 1 j)]
    _ ≤ _ := he
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      rw [mul_comm ((grow N p).law 1 j)]
      exact mul_le_mul_of_nonneg_left (grow_marginal N S qs caps (Nat.succ_pos j) p.d (p.accept j w))
        (mul_nonneg (hfn j) ((grow N p).law_nonneg (grow N p).total _ hj))

variable {n : ℕ}

def grown7 (N : ℕ) (d : Table n) (w : Fin n → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :=
  let C := plan7 k hk 0
  let p := grow N (axis d 0 C 2).eraseTarget
  (∑ e ∈ range (height7 d), geom7 e * max (completed7 d w x y e - k) 0)/(6-k) +
    ∑ j ∈ p.levels, ((if j = 0 then gamma7 k x y else 1) * p.law 1 j) *
      marginal univ ((later7 d C).map (grow N)) (j+1) p.d (p.accept j w)

theorem marginal7_le_grown (N : ℕ) (d : Table n) (w : Fin n → ℝ)
    {k x y : ℝ} (hk : k ≤ 3) (hx : x ≤ 4) (hy : y ≤ 4) :
    marginal7 d w k hk x y ≤ grown7 N d w k hk x y := by
  let C := plan7 k hk 0
  have hc : ∀ q ∈ later7 d C, Correct q (threshold q.p) := correct_later7 d 0 hk 0 0
  exact add_le_add le_rfl (grow_discount N univ (axis d 0 C 2).eraseTarget _
    hc w (gamma7_bounds hk hx hy).1 (gamma7_bounds hk hx hy).2)

end
end OddCoverSlots
#print axioms OddCoverSlots.grow_law
#print axioms OddCoverSlots.grow_marginal
#print axioms OddCoverSlots.marginal7_le_grown
