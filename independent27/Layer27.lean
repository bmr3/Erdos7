import Candidate27

namespace Exact27
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverInteger OddCoverReplay24
open OddCoverReplay25 OddCoverSymmetry25 OddCoverAxes Finset
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000
set_option Elab.async false
attribute [local irreducible] book OddCoverBatch21.price frame16

lemma same {p p' : Places} {g u v : ℕ}
    (hx : u = 0 → p.1 = p'.1) (hy : v = 0 → p.2 = p'.2)
    (i : Fin 39) (b : Fin 2) :
    freeAt g (rate g (lane i) p) b u v = freeAt g (rate g (lane i) p') b u v := by
  have h : rate g (lane i) p u v = rate g (lane i) p' u v := by
    funext z n
    have h₁ : topX (rowUnit p z) u = topX (rowUnit p' z) u := by
      rcases u with _|_|u
      · simp only [rowUnit,hx rfl]
      · rfl
      · rfl
    have h₂ : topY (colUnit (frame16 (g/560)).b p z) v =
        topY (colUnit (frame16 (g/560)).b p' z) v := by
      cases v
      · simp only [colUnit,hy rfl]
      · rfl
    simp only [rate,factor,h₁,h₂]
  unfold freeAt
  rw [h]

lemma leftY (j : ℕ) : (decodeV16 j).2 = (decodeV16 (j%28)).2 := by
  simp only [decodeV16,Prod.mk.injEq,Fin.ext_iff]
  omega

lemma leftX (j : ℕ) : (decodeV16 j).1 = (decodeV16 (28*(decodeV16 j).1.val)).1 := by
  simp only [decodeV16,Fin.ext_iff]
  omega

lemma edge {g : ℕ} {D : Caps} (h : check book g D = true) {j : ℕ}
    (hj : j < 140) (b : Fin 2) (i : Fin 39) {u : ℕ} (hu : u < 12) :
    freeAt g (rate g (lane i) (decodeV16 j)) b u 0 ≤ border D b i.val j u := by
  rcases u with _|_|u
  · exact cost (q:=0) (j:=j) (l:=0) h (by decide) hj (by decide) b i
  · rw [same (p':=target 14 (j%28)) (by omega) (fun _ => leftY j)]
    exact cost (q:=14) (j:=j%28) (l:=0) h (by decide) (Nat.mod_lt _ (by decide)) (by decide) b i
  · rw [same (p':=target 1 (j%28)) (by omega) (fun _ => leftY j)]
    exact cost (q:=1) (j:=j%28) (l:=u) h (by decide) (Nat.mod_lt _ (by decide))
      (show u < 10 by omega) b i

lemma acc_eq (f : ℕ → ℕ) (n : ℕ) : acc f n = ∑ v ∈ range n, f v := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,Finset.sum_range_succ]

theorem panel {g : ℕ} {D : Caps} (h : check book g D = true)
    (j : ℕ) (b : Fin 2) (i : Fin 39) :
    let f := freeAt g (rate g (lane i) (decodeV16 j)) b
    rowSum f + insideSum f ≤ vertical D b i.val (decodeV16 j).1.val := by
  unfold vertical rowSum insideSum
  simp only [acc_eq]
  refine Nat.add_le_add (sum_le_sum fun l hl => ?_) (sum_le_sum fun u hu => sum_le_sum fun l hl => ?_)
  · rw [same (p':=target 2 (decodeV16 j).1.val) (fun _ => leftX j) (by omega)]
    exact cost (q:=2) (j:=(decodeV16 j).1.val) (l:=l) h (by decide)
      (decodeV16 j).1.isLt (mem_range.mp hl) b i
  · have hu' := mem_range.mp hu
    rw [same (p':=target (u+3) 0) (by omega) (by omega)]
    have hx : ux (u+3) l = u+1 := by unfold ux;split_ifs <;> omega
    have hy : vy (u+3) l = l+1 := by unfold vy;split_ifs <;> omega
    have hsize : size (u+3) = 8 := by
      simp [size,show u+3 ≠ 14 by omega]
    have hl' : l < size (u+3) := hsize.symm ▸ (mem_range.mp hl : l < 8)
    have hb := cost (q:=u+3) (j:=0) (l:=l) h (by omega)
      (by unfold count;split_ifs <;> omega) hl' b i
    rwa [hx,hy] at hb
end
end Exact27
#print axioms Exact27.edge
#print axioms Exact27.panel
