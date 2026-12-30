import PartPos15
import Whole15
import ResFrac17
/-! Evaluate the collapsed layer, its two positive-exponent alternatives
and its endpoint mass exactly. -/
namespace OddCoverResidual
open Finset OddCoverSlots OddCoverGroups OddCoverAnalytic OddCoverSplit
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

lemma dens_eq (p : ℕ) (c : Fr) (j : ℕ) :
    val (dens p c j) = density15 p (val c) j := by
  simp [dens,density15,apply_ite val]

lemma surv_eq (p : ℕ) (c : Fr) (j : ℕ) :
    val (surv p c j) = survival p (val c) j := by
  simp [surv,survival,apply_ite val]

lemma unit_eq (i j : ℕ) : val (unit i j) = atom i j := by
  simp [unit,atom,apply_ite val]

lemma portion_eq (k m : ℕ) : val (portion k m) = frac12 k m := by
  simp [portion,frac12,apply_ite val]

lemma mix_eq (k m s i : ℕ) : val (mix k m s i) = blend k m s (atom i) := by
  simp [mix,blend,apply_ite val,unit_eq,portion_eq]

lemma mass_eq (p : ℕ) (c : Fr) (m : ℕ) (hp : 1 ≤ p) :
    val (mass p c m) = mass2 p (val c) m := by
  simp [mass,mass2,val_interval,dens_eq,Nat.cast_sub hp]

lemma within {m j : ℕ} (hm : 0 < m) (hj : j < 15/m) :
    1 ≤ m*(j+1) ∧ m*(j+1) ≤ 16 := by
  refine ⟨Nat.mul_pos hm (Nat.succ_pos _),le_trans ?_ (show 15 ≤ 16 by decide)⟩
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hm).mp hj

lemma col_eq (p : ℕ) (c : Fr) (d m : ℕ) (f : ℕ → Fr) (g : ℕ → ℝ)
    (hm : 0 < m) (he : ∀ t, 1 ≤ t → t ≤ 16 → val (f t) = g t) :
    val (col p c d m f) = collapse p (val c) d m g := by
  simp only [col,val_add,val_mul,val_interval,dens_eq,surv_eq,collapse,
    he 16 (by decide) le_rfl]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ha,hb⟩ := within hm (mem_Ico.mp hj).2
  rw [he _ ha hb]

lemma col2_eq (p : ℕ) (c : Fr) (m : ℕ) (f : ℕ → Fr) (g : ℕ → ℝ) (hp : 1 ≤ p)
    (hm : 0 < m) (he : ∀ t, 1 ≤ t → t ≤ 16 → val (f t) = g t) :
    val (col2 p c m f) = collapse2 p (val c) m g := by
  simp only [col2,val_add,val_mul,val_num,val_interval,dens_eq,mass_eq _ _ _ hp,collapse2,
    he 16 (by decide) le_rfl]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ha,hb⟩ := within hm (mem_Ico.mp hj).2
  rw [he _ ha hb]

lemma joint_eq (p : ℕ) (c : Fr) (d m : ℕ) (f : ℕ → ℕ → Fr) (g : ℕ → ℕ → ℝ)
    (hp : 1 ≤ p) (hm : 0 < m)
    (he : ∀ e, e ≤ 2 → ∀ t, 1 ≤ t → t ≤ 16 → val (f e t) = g e t) :
    val (joint p c d m f) =
      collapse p (val c) d m (g 0) + collapse p (val c) 1 m (g 1) +
        collapse2 p (val c) m (g 2) := by
  rw [joint,val_add,val_add,col_eq _ _ _ _ _ _ hm (he 0 (by decide)),
    col_eq _ _ _ _ _ _ hm (he 1 (by decide)),col2_eq _ _ _ _ _ hp hm (he 2 le_rfl)]

end OddCoverResidual
#print axioms OddCoverResidual.joint_eq
