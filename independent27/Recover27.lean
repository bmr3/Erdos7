import Layer27
import Numeric26
import PaidZero26
import Fewer26

namespace Exact27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 OddCoverCols20 CommonCorner26
set_option maxRecDepth 55000
set_option maxHeartbeats 2500000
set_option Elab.async false

lemma mapped (xs : List ℕ) (u j : ℕ) :
    digit (((xs.map clean)[u]?).getD 0) j = piece xs j u := by
  unfold piece
  rw [List.getElem?_map]
  cases xs[u]? <;> rfl

lemma elem {α : Type} (f : ℕ → α) {k n : ℕ} (h : k < n) :
    ((List.range n).map f).toArray[k]? = some (f k) := by
  rw [Array.getElem?_eq_getElem (by simp [h]),List.getElem_toArray,List.getElem_map,List.getElem_range]

theorem link_sound {e : Entry} {D : Caps} {b : Fin 2} {j : ℕ}
    (hc : check book e.g D = true) (h : link D e b = true) (hj : j < 140) :
    SplitPieces e j b := by
  simp only [link,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  let i : Fin 39 := ⟨plane e.tag,h.1⟩
  have a := h.2 j (List.mem_range.mpr hj)
  refine ⟨i,rfl,fun u hu => ?_,?_⟩
  · rw [← singleEdge_eq _ _ _ _ hu]
    apply (edge hc hj b i hu).trans
    cases u with
    | zero => simpa only [mapped] using a.1.1
    | succ u =>
      have hu' : u < 11 := by omega
      have t := a.2 u (List.mem_range.mpr hu')
      rw [elem _ (Nat.mod_lt j (show 0 < 28 by decide)),Option.getD_some,elem _ hu',
        Option.getD_some,mapped] at t
      change border D b i.val (j%28) (u+1) ≤ _ at t
      cases u <;> simpa only [border,Nat.mod_mod] using t
  · apply (panel hc j b i).trans
    have t := a.1.2
    rw [elem _ (decodeV16 j).1.isLt,Option.getD_some,mapped] at t
    exact t
end Exact27
#print axioms Exact27.link_sound
