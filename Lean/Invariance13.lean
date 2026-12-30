import PressureBound13

/-!
# Removing rows carrying zero weight

The height of an axis may decrease when labels disappear. Centering at
the terminal value makes the entire discarded tail vanish, regardless
of the change in probability at the last retained level. The first two
marks in the 7-coordinate are always retained by the definition of height7.
-/
namespace OddCoverMixed
open Finset OddCoverLive OddCoverBridge
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
variable {m n : ℕ} {f : Fin m → Fin n}

private lemma sum_restrict13 (hf : Function.Injective f) (v : Fin n → ℝ)
    (hv : ∀ k, k ∉ Set.range f → v k = 0) :
    ∑ k, v k = ∑ i, v (f i) := by
  rw [← sum_image (f:=v) (s:=univ) (g:=f) hf.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  exact hv k fun ⟨i,h⟩ => hk (mem_image.mpr ⟨i,mem_univ _,h⟩)

private structure Restricts (f : Fin m → Fin n) (q : Axis (Fin n)) (r : Axis (Fin m)) : Prop where
  prime : q.p = r.p
  cap : q.c = r.c
  pad : q.pad = r.pad
  height : r.H ≤ q.H
  depth : ∀ i, q.d (f i) = r.d i

private inductive Related (f : Fin m → Fin n) :
    List (Axis (Fin n)) → List (Axis (Fin m)) → Prop
  | nil : Related f [] []
  | cons {q r qs rs} : Restricts f q r → Related f qs rs → Related f (q::qs) (r::rs)

variable {q : Axis (Fin n)} {r : Axis (Fin m)}
    {qs : List (Axis (Fin n))} {rs : List (Axis (Fin m))}

private lemma active_rel (h : Related f qs rs) (i : Fin m) :
    active qs (f i) ↔ active rs i := by
  induction h with
  | nil => simp [active]
  | cons hr _ ih =>
    unfold active at *
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,hr.depth,ih]

private lemma loss_rel (hf : Function.Injective f)
    (h : Restricts f q r) (ht : Related f qs rs)
    (w : Fin n → ℝ) (hw : ∀ k, k ∉ Set.range f → w k = 0) :
    q.loss (endpoints q qs univ) w =
      r.loss (endpoints r rs univ) (w ∘ f) := by
  simp only [Axis.loss,Axis.budget,h.cap,h.pad,h.prime,endpoints,sum_filter]
  rw [sum_restrict13 hf]
  · simp only [h.depth,active_rel ht,Function.comp_apply]
  · intro k hk
    simp [hw k hk]

private lemma folded_law (h : Restricts f q r) (G : ℕ → ℝ)
    (hG : ∀ j, r.H ≤ j → G j = G r.H) :
    (∑ j ∈ q.levels, q.law 1 j * G j) = ∑ j ∈ r.levels, r.law 1 j * G j := by
  have center (a : Axis (Fin n)) :
      (∑ j ∈ a.levels, a.law 1 j * (G j - G r.H)) =
      (∑ j ∈ a.levels, a.law 1 j * G j) - G r.H := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,a.law_mass,one_mul]
  have cen : (∑ j ∈ r.levels, r.law 1 j * (G j - G r.H)) =
      (∑ j ∈ r.levels, r.law 1 j * G j) - G r.H := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,r.law_mass,one_mul]
  have eq :
      (∑ j ∈ q.levels, q.law 1 j * (G j - G r.H)) =
      ∑ j ∈ r.levels, r.law 1 j * (G j - G r.H) := by
    have hsub : r.levels ⊆ q.levels := range_mono (Nat.succ_le_succ h.height)
    rw [← sum_subset hsub (f:=fun j => q.law 1 j * (G j - G r.H)) (by
      intro j _ hj
      have hv : ¬j < r.H+1 := fun h' => hj (mem_range.mpr h')
      simp only [hG j (by omega), sub_self,mul_zero])]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : r.H ≤ j
    · simp [hG j hj]
    have hu := h.height
    simp only [Axis.law,Axis.tail,h.prime,h.cap,if_pos (by omega : j ≤ q.H),
      if_pos (by omega : j+1 ≤ q.H),if_pos (by omega : j ≤ r.H),
      if_pos (by omega : j+1 ≤ r.H)]
  rw [center,cen] at eq
  exact sub_left_inj.mp eq

private lemma accept_rel (h : Restricts f q r) (w : Fin n → ℝ) (j : ℕ) :
    q.accept j w ∘ f = r.accept j (w ∘ f) := by
  funext i
  simp only [Function.comp_apply,Axis.accept,h.depth]

private lemma accept_full (r : Axis (Fin m)) (w : Fin m → ℝ) {j : ℕ} (hj : r.H ≤ j) :
    r.accept j w = w := by
  funext i
  simp [Axis.accept,(r.hd i).trans hj]

private lemma charge_rel (hf : Function.Injective f) (ht : Related f qs rs)
    (w : Fin n → ℝ) (hw : ∀ k, k ∉ Set.range f → w k = 0) :
    charge univ qs w = charge univ rs (w ∘ f) := by
  induction ht generalizing w with
  | nil => rfl
  | @cons q r qs rs hr ht ih =>
    rw [charge,charge,loss_rel hf hr ht w hw]
    congr 1
    let G (j : ℕ) := charge univ rs (r.accept j (w ∘ f))
    have hG (j : ℕ) (hj : r.H ≤ j) : G j = G r.H := by
      simp only [G, accept_full _ _ hj,accept_full r _ le_rfl]
    refine Eq.trans ?_ (folded_law hr G hG)
    refine sum_congr rfl fun j _ => ?_
    rw [ih _ (by intro i hi; simp [Axis.accept,hw i hi]),accept_rel hr]

private lemma height_mono (d : Table n) (f : Fin m → Fin n) (p : Fin 9) :
    univ.sup (fun i => (d ∘ f) i p) ≤ univ.sup (fun k => d k p) := by
  refine Finset.sup_le fun i _ => ?_
  exact le_sup (f:=fun k => d k p) (mem_univ (f i))

private lemma axis_rel (d : Table n) (C : Config) (f : Fin m → Fin n) (p : Fin 9) :
    Restricts f (axis d 0 C p).eraseTarget (axis (d ∘ f) 0 C p).eraseTarget :=
  ⟨rfl,rfl,rfl,max_le_max le_rfl (height_mono d f p),fun _ => rfl⟩

private lemma later_rel (d : Table n) (C : Config) (f : Fin m → Fin n) :
    Related f (later7 d C) (later7 (d ∘ f) C) := by
  simp only [later7,after11,List.map_cons,List.map_nil]
  repeat' first | exact Related.nil | refine Related.cons (axis_rel _ _ _ _) ?_

private lemma raw_rel (d : Table n) (w : Fin n → ℝ) (hf : Function.Injective f)
    (hw : ∀ k, k ∉ Set.range f → w k = 0) :
    raw7 d w = raw7 (d ∘ f) (w ∘ f) := by
  simp only [raw7,sum_filter]
  rw [sum_restrict13 hf]
  · rfl
  · intro i hi
    simp [hw i hi]

private lemma count_rel (d : Table n) (w : Fin n → ℝ) (hf : Function.Injective f)
    (hw : ∀ k, k ∉ Set.range f → w k = 0) (e : ℕ) :
    count7 d w e = count7 (d ∘ f) (w ∘ f) e := by
  simp only [count7,ends7,sum_filter]
  rw [sum_restrict13 hf]
  · rfl
  · intro i hi
    simp [hw i hi]

private lemma first_zero (d : Table m) (w : Fin m → ℝ) {e : ℕ}
    (he : height7 d ≤ e) (x y : ℝ) {k : ℝ} (hlo : 1 ≤ k) :
    max (completed7 d w x y e - k) 0 = 0 := by
  unfold height7 at he
  have h : count7 d w e = 0 := by
    refine sum_eq_zero fun i _ => if_neg ?_
    have h' : d i 2 ≤ univ.sup (fun j => d j 2) := le_sup (f:=fun j => d j 2) (mem_univ _)
    omega
  simp only [completed7,h,mark7,if_neg (by omega : e ≠ 0),if_neg (by omega : e ≠ 1),
    add_zero,max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  exact max_eq_right (sub_nonpos.mpr hlo)

private lemma first_rel (d : Table n) (w : Fin n → ℝ) (hf : Function.Injective f)
    (hw : ∀ k, k ∉ Set.range f → w k = 0) (x y : ℝ) {k : ℝ} (hlo : 1 ≤ k) :
    (∑ e ∈ range (height7 d), geom7 e * max (completed7 d w x y e - k) 0) =
    ∑ e ∈ range (height7 (d ∘ f)), geom7 e * max (completed7 (d ∘ f) (w ∘ f) x y e - k) 0 := by
  have hh (e : ℕ) : completed7 d w x y e = completed7 (d ∘ f) (w ∘ f) x y e := by
    rw [completed7,completed7,count_rel d w hf hw]
  simp only [hh]
  symm
  refine sum_subset (range_mono (Nat.add_le_add_right (height_mono d f 2) 2)) ?_
  intro e _ he
  have h : height7 (d ∘ f) ≤ e := le_of_not_gt (fun hh => he (mem_range.mpr hh))
  exact mul_eq_zero_of_right _ (first_zero _ _ h x y hlo)

private lemma discounted_rel (hf : Function.Injective f) (hr : Restricts f q r)
    (hp : 1 ≤ r.H) (ht : Related f qs rs)
    (w : Fin n → ℝ) (hw : ∀ k, k ∉ Set.range f → w k = 0) (γ : ℝ) :
    (∑ j ∈ q.levels, ((if j = 0 then γ else 1) * q.law 1 j) *
      charge univ qs (q.accept j w)) =
    ∑ j ∈ r.levels, ((if j = 0 then γ else 1) * r.law 1 j) *
      charge univ rs (r.accept j (w ∘ f)) := by
  let G (j : ℕ) := (if j = 0 then γ else 1) * charge univ rs (r.accept j (w ∘ f))
  have hG (j : ℕ) (hj : r.H ≤ j) : G j = G r.H := by
    simp only [G,if_neg (by omega : j ≠ 0),if_neg (by omega : r.H ≠ 0),
      accept_full _ _ hj,accept_full r _ le_rfl]
  refine Eq.trans ?_ ((folded_law hr G hG).trans ?_)
  · refine sum_congr rfl fun j _ => ?_
    rw [charge_rel hf ht _ (by intro i hi; simp [Axis.accept,hw i hi]),accept_rel hr]
    dsimp only [G]
    ring
  · refine sum_congr rfl fun j _ => ?_
    dsimp only [G]
    ring

/-- Removing arbitrary zero-weight rows preserves the explicit discounted
price at every real cap in [1,3]. This includes the empty retained table. -/
theorem explicit7_restrict_real (d : Table n) (w : Fin n → ℝ)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hw : ∀ k, k ∉ Set.range f → w k = 0)
    (k : ℝ) (hlo : 1 ≤ k) (hk : k ≤ 3) (x y : ℝ) :
    explicit7 d w k hk x y = explicit7 (d ∘ f) (w ∘ f) k hk x y := by
  have e : padded7 d w k hk x y = padded7 (d ∘ f) (w ∘ f) k hk x y := by
    rw [padded7,padded7,raw_rel d w hf hw]
  simp only [explicit7,e]
  rw [first_rel d w hf hw x y hlo]
  exact congrArg (_ + ·) (discounted_rel hf (axis_rel d _ f 2) (le_max_left _ _)
    (later_rel d _ f) w hw (gamma7 k x y))

theorem explicit7_restrict (d : Table n) (w : Fin n → ℝ)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hw : ∀ k, k ∉ Set.range f → w k = 0) (i : Fin 3) (x y : ℝ) :
    explicit7 d w (knob i) (knob_le i) x y =
      explicit7 (d ∘ f) (w ∘ f) (knob i) (knob_le i) x y :=
  explicit7_restrict_real d w f hf hw _ (knob_lo i) (knob_le i) x y

end
end OddCoverMixed
#print axioms OddCoverMixed.explicit7_restrict_real
#print axioms OddCoverMixed.explicit7_restrict
