import Monotone15
import Slots14

/-! The injection between the mixed-radix slot indices when one of the
radices increases. Each already active label retains the same cofactor.
This controls the true marginal cost, not only its constant part. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {ι : Type*} {m n : ℕ} {b c : ι → ℕ} {w v : ι → ℝ}

structure Emb (m n : ℕ) (b c : ι → ℕ) (w v : ι → ℝ) where
  src : 0 < m
  le : m ≤ n
  f : ℕ → ℕ
  bound : ∀ i < m, f i < n
  inj : Set.InjOn f (range m)
  zero : f 0 = 0
  keeps : ∀ i, w i = 1 → v i = 1 ∧ c i = f (b i)

def Emb.refl (hm : 0 < m) (b : ι → ℕ) (w : ι → ℝ) : Emb m m b b w w where
  src := hm
  le := le_rfl
  f := id
  bound _ hi := hi
  inj := Set.injOn_id _
  zero := rfl
  keeps _ h := ⟨h,rfl⟩

def changeBase (f : ℕ → ℕ) (j k : ℕ) (x : ℕ) :=
  f (x/(j+1)) * (k+1) + x % (j+1)

lemma changeBase_eq (f : ℕ → ℕ) (j k a r : ℕ) (hr : r ≤ j) :
    changeBase f j k (a*(j+1)+r) = f a * (k+1)+r := by
  unfold changeBase
  have h : r < j+1 := by omega
  rw [Nat.add_comm (a*(j+1)),Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt h,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

def Emb.step (E : Emb m n b c w v) (q : Axis ι) {j k : ℕ} (h : j ≤ k) :
    Emb (m*(j+1)) (n*(k+1)) (extend q j b) (extend q k c) (q.accept j w) (q.accept k v) where
  src := Nat.mul_pos E.src (Nat.succ_pos _)
  le := Nat.mul_le_mul E.le (Nat.succ_le_succ h)
  f := changeBase E.f j k
  bound x hx := by
    have hu := E.bound (x/(j+1)) ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hx)
    have hr := Nat.mod_lt x (show 0 < j+1 by omega)
    have hl := Nat.mul_le_mul_right (k+1) hu
    rw [Nat.succ_mul] at hl
    unfold changeBase
    omega
  inj := by
    intro x hx y hy he
    have h₁ := Nat.mod_lt x (show 0 < j+1 by omega)
    have h₂ := Nat.mod_lt y (show 0 < j+1 by omega)
    obtain ⟨ha,hr⟩ := OddCoverShape.radix (j:=k)
      (a:=E.f (x/(j+1))) (b:=E.f (y/(j+1)))
      (u:=x%(j+1)) (v:=y%(j+1)) (by omega) (by omega) he
    have hq := E.inj (mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (mem_range.mp hx)))
      (mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (mem_range.mp hy))) ha
    calc
      x = x%(j+1) + (j+1)*(x/(j+1)) := (Nat.mod_add_div x _).symm
      _ = y := by rw [hq,hr,Nat.mod_add_div]
  zero := by simp [changeBase,E.zero]
  keeps i hi := by
    by_cases hu : q.d i ≤ j
    · rw [Axis.accept,if_pos hu] at hi
      obtain ⟨hv,he⟩ := E.keeps i hi
      refine ⟨by rw [Axis.accept,if_pos (hu.trans h),hv],?_⟩
      rw [extend,extend,he,changeBase_eq E.f j k _ _ hu]
    · simp [Axis.accept,hu] at hi

theorem Emb.stage (E : Emb m n b c w v) (q : Axis ι) (L : Finset ι) {k : ℕ}
    (hc : Correct q k) :
    variableStage q L k m b w ≤ variableStage q L k n c v := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left ?_ (geom_nonneg q a)) hc.2.1.le
  refine entry_embed k E.src E.le _ _ E.f E.bound E.inj ?_ ?_
  · intro i hi
    refine ⟨fun h => h.symm ▸ E.zero,fun h =>
      E.inj (mem_range.mpr hi) (mem_range.mpr E.src) (h.trans E.zero.symm)⟩
  intro j _
  refine max_le_max le_rfl (card_le_card ?_)
  intro i hi
  obtain ⟨hi,ha,hb,hw⟩ := mem_filter.mp hi
  obtain ⟨hv,he⟩ := E.keeps i hw
  exact mem_filter.mpr ⟨hi,ha,he.trans (congrArg E.f hb),hv⟩

theorem Emb.marginal_le (E : Emb m n b c w v) (S : Finset ι) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p)) :
    marginal S qs m b w ≤ marginal S qs n c v := by
  induction qs generalizing m n b c w v with
  | nil => simp [marginal]
  | cons q qs ih =>
    rw [marginal,marginal]
    refine add_le_add (E.stage _ _ (caps q (List.mem_cons_self ..))) (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ?_ (q.law_nonneg q.total j hj))
    exact ih (E.step q (le_refl j)) (fun r hr => caps r (List.mem_cons_of_mem _ hr))

theorem marginal_step (S : Finset ι) (q : Axis ι) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p))
    (hm : 0 < m) (b : ι → ℕ) (w : ι → ℝ) :
    Monotone (fun j => marginal S qs (m*(j+1)) (extend q j b) (q.accept j w)) :=
  fun _ _ h => ((Emb.refl hm b w).step q h).marginal_le S qs caps

end
end OddCoverSlots
#print axioms OddCoverSlots.Emb.step
#print axioms OddCoverSlots.Emb.stage
#print axioms OddCoverSlots.marginal_step
