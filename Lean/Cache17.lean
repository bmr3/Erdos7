import AxisMax17

/-! A decomposition of a complete layer sum into four tables indexed by
both vertex coordinates, only the first, only the last two, and neither.
This keeps all ceilings within their respective layers. -/
namespace OddCoverAxes
open Finset
set_option maxHeartbeats 800000

abbrev LayerTable := ℕ → ℕ → Cube → ℕ

structure Slices where
  corners : Cube → ℕ
  rows : Fin 5 → ℕ
  cols : Fin 4 × Fin 7 → ℕ
  tail : ℕ

def Slices.eval (A : Slices) (p : Cube) :=
  A.corners p + A.rows p.1 + (A.cols p.2 + A.tail)

def cut (e U V : ℕ) (T : LayerTable) : Slices where
  corners p := sumN (fun u => T u 0 p) e
  rows x := sumN (fun u => sumN (fun v => T u (v+1) (x,0,0)) V) e
  cols y := sumN (fun u => T (e+u) 0 (0,y)) U
  tail := sumN (fun u => sumN (fun v => T (e+u) (v+1) (0,0,0)) V) U

def Independent (e : ℕ) (T : LayerTable) : Prop :=
  ∀ u v (p q : Cube), (u < e → p.1 = q.1) → (v = 0 → p.2 = q.2) → T u v p = T u v q

def uncached (e U V : ℕ) (T : LayerTable) (p : Cube) :=
  ∑ u ∈ range (e+U), ∑ v ∈ range (V+1), T u v p

theorem Independent.eval {e : ℕ} {T : LayerTable} (h : Independent e T) (U V : ℕ)
    (p : Cube) : (cut e U V T).eval p = uncached e U V T p := by
  simp only [Slices.eval,cut,sumN_eq,uncached]
  rw [sum_range_add,← sum_add_distrib,← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro u _
    rw [sum_range_succ',add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) rfl
    exact fun v _ => h _ _ _ _ (fun _ => rfl) (by simp)
  · intro u _
    rw [sum_range_succ',add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) (h _ _ _ _ (by omega) (fun _ => rfl))
    exact fun v _ => h _ _ _ _ (by omega) (by simp)

def cutMax (e U V : ℕ) (T : Marks → LayerTable) (p : Cube) :=
  marksMax fun q => (cut e U V (T q)).eval p

theorem cutMax_eq {e : ℕ} {T : Marks → LayerTable} (h : ∀ q, Independent e (T q))
    (U V : ℕ) (p : Cube) :
    cutMax e U V T p = univ.sup (fun q => uncached e U V (T q) p) := by
  rw [cutMax,marksMax_eq]
  exact sup_congr rfl (fun q _ => (h q).eval U V p)

def cost (e U V : ℕ) := 140*e + 5*e*V + 28*U + U*V
theorem cost_exact : cost 1 11 8 = 576 ∧ cost 2 10 8 = 720 ∧
    140 * 12 * 9 = 15120 := by decide

end OddCoverAxes
#print axioms OddCoverAxes.Independent.eval
#print axioms OddCoverAxes.cutMax_eq
