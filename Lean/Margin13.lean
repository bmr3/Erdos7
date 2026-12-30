import PressureBound13
import Truncate13
import Transfer13
import Invariance13

/-! The attainable local margin for a bounded input. -/
namespace OddCoverMargin
open OddCoverLive OddCoverMixed OddCoverTriple OddCoverAnalytic Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n m : ℕ}

abbrev Height := Fin 9 → ℕ
abbrev Choice := Fin 3 × Fin 5 × Fin 5
def box (A B : ℕ) := range (3^A) ×ˢ range (5^B)
def size (A B : ℕ) : ℝ := 3^A * 5^B
def foldPoint (H : Height) (z : Point) : Point := (z.1 % (3^H 0), z.2 % (5^H 1))
def small (H : Height) (d : Table n) (i : Fin n) := ∀ j, d i j ≤ H j

def residue (d t : Table n) : Table n := fun i j =>
  if j = 0 then t i j % 3^d i j else if j = 1 then t i j % 5^d i j else 0

def margin (d t : Table n) (z : Point) (c : Choice) : ℝ :=
  if free d t z.1 z.2 then
    min 1 (max 0 (1-localPrice d t c.1 c.2.1.val c.2.2.val z))
  else 0

def omitted (H : Height) (d : Table n) := univ.filter (fun i => ¬small H d i)
def loss (H : Height) (d t : Table n) (z : Point) : ℝ :=
  ∑ i ∈ omitted H d, weight (seven d::rest d) i * weights d t z.1 z.2 i

lemma loss_nn (H : Height) (d t : Table n) (z : Point) : 0 ≤ loss H d t z :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nn _ _) (weights_nn _ _ _ _ _)

theorem anchor_fold {H : Height} {d t : Table n} {i : Fin n} (hi : small H d i) (z : Point) :
    Anchor d (residue d t) (foldPoint H z).1 (foldPoint H z).2 i ↔ Anchor d t z.1 z.2 i := by
  have aux (p e E u v : ℕ) (h : e ≤ E) :
      u % p^E ≡ v % p^e [MOD p^e] ↔ u ≡ v [MOD p^e] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p h), Nat.mod_mod]
  simp only [Anchor,residue,foldPoint,if_neg (show (1:Fin 9) ≠ 0 by decide)]
  exact and_congr (aux 3 _ _ _ _ (hi 0)) (aux 5 _ _ _ _ (hi 1))

lemma range_tiling (A N : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ range (A*N), f (u % A)) = (N:ℝ) * ∑ u ∈ range A, f u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hx)]

lemma fold_sum (H : Height) (a b : ℕ) (F : Point → ℝ) :
    (∑ z ∈ box (H 0+a) (H 1+b), F (foldPoint H z)) =
      size a b * ∑ z ∈ box (H 0) (H 1), F z := by
  unfold box size
  rw [sum_product, sum_product, pow_add,pow_add]
  simp only [foldPoint]
  have aux (x : ℕ) : (∑ y ∈ range (5^H 1 * 5^b), F (x,y % 5^H 1)) =
      (5:ℝ)^b * ∑ y ∈ range (5^H 1), F (x,y) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using range_tiling (5^H 1) (5^b) (fun y => F (x,y))
  simp only [aux,← mul_sum]
  have hx := range_tiling (3^H 0) (3^a) (fun x => ∑ y ∈ range (5^H 1), F (x,y))
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hx
  rw [hx]
  ring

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

lemma box_area {a b : ℕ} (d t : Table n) (i : Fin n)
    (ha : d i 0 ≤ a) (hb : d i 1 ≤ b) :
    (∑ z ∈ box a b, weights d t z.1 z.2 i) ≤
      (size a b) / (3^d i 0 * 5^d i 1) := by
  let T := (box a b).filter (fun z => Anchor d t z.1 z.2 i)
  have hsub : T ⊆ band 3 (a) (d i 0) (t i 0) ×ˢ band 5 (b) (d i 1) (t i 1) := by
    intro z hz
    obtain ⟨hu,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,he.1⟩,mem_filter.mpr ⟨hy,he.2⟩⟩
  have h := card_le_card hsub
  rw [card_product] at h
  have e := h.trans (Nat.mul_le_mul (band_card (by decide) ha) (band_card (by decide) hb))
  have e' : T.card * (3^d i 0 * 5^d i 1) ≤ 3^a * 5^b := by
    apply (Nat.mul_le_mul_right _ e).trans_eq
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
  simp only [weights,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [le_div_iff₀ (by positivity)]
  unfold size
  exact_mod_cast e'

theorem integrated_loss (H : Height) (d t : Table n) (a b : ℕ)
    (ha : ∀ i, d i 0 ≤ a) (hb : ∀ i, d i 1 ≤ b) :
    (∑ z ∈ box a b, loss H d t z) ≤ size a b *
      ∑ i ∈ omitted H d, weight (seven d::rest d) i / (3^d i 0 * 5^d i 1) := by
  unfold loss
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (box_area d t i (ha i) (hb i)) (weight_nn _ _)).trans_eq (by ring)

lemma pure_weight (d : Table n) (i : Fin n) (h : Pure d i) :
    weight (seven d::rest d) i = 1 := by
  apply weight_inactive
  rintro ⟨q,hq,hpos⟩
  simp only [rest,later7,after11,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [OddCoverTriple.seven,axis,Axis.eraseTarget] at hpos
    exact (Nat.ne_of_gt hpos) (h _ (by decide))

lemma lost_free {d t : Table n} {H : Height} {f : Fin m → Fin n} (z : Point)
    (hr : ∀ i, small H d i ↔ i ∈ Set.range f)
    (hs : free (d ∘ f) (residue d t ∘ f) (foldPoint H z).1 (foldPoint H z).2)
    (hf : ¬free d t z.1 z.2) : 1 ≤ loss H d t z := by
  unfold free at hf
  push_neg at hf
  obtain ⟨k,hk,hp⟩ := hf
  have hd : Pure d k := fun i hi => Nat.eq_zero_of_le_zero (hp i hi)
  have hn : ¬small H d k := by
    intro e
    obtain ⟨j,rfl⟩ := (hr k).mp e
    obtain ⟨i,hi,he⟩ := hs j ((anchor_fold e z).mpr hk)
    exact (Nat.ne_of_gt he) (hd i hi)
  have he : k ∈ omitted H d := mem_filter.mpr ⟨mem_univ _,hn⟩
  unfold loss
  apply le_trans _ (single_le_sum (f:=fun i =>
    weight (seven d::rest d) i * weights d t z.1 z.2 i)
      (fun i _ => mul_nonneg (weight_nn _ _) (weights_nn _ _ _ _ _)) he)
  simp [pure_weight d k hd,weights,hk]

end
end OddCoverMargin
#print axioms OddCoverMargin.integrated_loss
#print axioms OddCoverMargin.lost_free
