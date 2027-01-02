import LocalLink25
import Complete24
import PartOrigins25

namespace Zero26
open OddCoverReplay24 OddCoverReplay25 Local25
set_option maxHeartbeats 130000000
set_option maxRecDepth 60000
set_option Elab.async false
attribute [local irreducible] entriesSplit24x000 IndependentData CommonData

theorem first78 : 78 ≤ entriesSplit24x000.length := by decide +kernel
theorem outside : (entriesSplit24x000.drop 78).all (fun e => e.g != 0) = true :=
  by decide +kernel
theorem rest : (IndependentData.drop 1).all (fun xs => xs.all (fun e => e.g != 0)) = true :=
  by decide +kernel
theorem omitted : CommonData.all (fun xs => xs.all (fun e => e.g != 0)) = true :=
  by decide +kernel

theorem valid (i : Fin 39) (b : Fin 2) : Valid false (atPos i.val b.val) := by
  apply passSplit24x000
  have h : 2*i.val+b.val < entriesSplit24x000.length := by have := first78;omega
  unfold atPos
  rw [List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem locate {xs : List Entry} (hx : xs ∈ IndependentData) {e : Entry}
    (he : e ∈ xs) (hg : e.g = 0) :
    ∃ i : Fin 39, ∃ b : Fin 2, e = atPos i.val b.val := by
  have h : IndependentData = entriesSplit24x000 :: IndependentData.drop 1 := by unfold IndependentData; rfl
  rw [h] at hx
  rcases List.mem_cons.mp hx with rfl|ht
  · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
    have hk : j < 78 := by
      by_contra! hn
      have hm : entriesSplit24x000[j] ∈ entriesSplit24x000.drop 78 := by
        apply List.mem_iff_getElem.mpr
        refine ⟨j-78,by rw [List.length_drop];omega,?_⟩
        rw [List.getElem_drop]
        simp only [Nat.add_sub_of_le hn]
      have ho := List.all_eq_true.mp outside _ hm
      simp [hg] at ho
    refine ⟨⟨j/2,by omega⟩,⟨j%2,by omega⟩,?_⟩
    dsimp only [atPos]
    rw [show 2*(j/2)+j%2=j by omega,List.getElem?_eq_getElem hj,Option.getD_some]
  · have ho := List.all_eq_true.mp (List.all_eq_true.mp rest _ ht) _ he
    simp [hg] at ho

theorem tariffs : OddCoverSum21.tags.all (fun t =>
    (List.finRange 39).any fun i => (atPos i.val 0).tag == t.1 &&
      (atPos i.val 1).tag == t.1) = true := by decide +kernel
end Zero26
#print axioms Zero26.locate
