import Mathlib.Tactic.FinCases
import SpatialCheck27
import LeafLow27
namespace Spatial27
open OddCoverTail26 OddCoverTotals25
set_option maxHeartbeats 8000000
set_option maxRecDepth 56000
set_option Elab.async false

theorem middleCount : rowsMiddle.length = 209 := by decide +kernel
theorem leafCount : (terminal.zip rowsLeaf).length = 107 := by decide +kernel

lemma complete {α : Type} {xs : List α} {f : α → Bool} {k n : ℕ} (hk : 0 < k)
    (hn : xs.length ≤ k*n)
    (hs : ∀ j : Fin n, ((xs.drop (k*j.val)).take k).all f = true) : xs.all f = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have hj : i/k < n := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm];omega)
  apply List.all_eq_true.mp (hs ⟨i/k,hj⟩)
  have ha := Nat.mod_add_div i k
  have hb := Nat.mod_lt i hk
  apply List.mem_iff_getElem.mpr
  refine ⟨i%k,?_,?_⟩
  · simp only [List.length_take,List.length_drop];omega
  · rw [List.getElem_take,List.getElem_drop]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem]
    congr 1
    change k*(i/k)+i%k=i
    omega
end Spatial27
