import Orbit15

/-! Generate reorderings from ordinary permutations of rows and columns.
The location deleted from the block numbering never changes. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {F : Frame}

private theorem number_surj : ∀ (b : Fin 2) (i : Block),
    ∃ v : Fin 2 × Col, v ≠ (b,0) ∧ blockNumber b v = i := by decide +kernel

private def inverseBlock (b : Fin 2) (i : Block) := (number_surj b i).choose

private lemma number_left (b : Fin 2) (v : Fin 2 × Col) (hv : v ≠ (b,0)) :
    inverseBlock b (blockNumber b v) = v :=
  blockNumber_inj b _ _ (number_surj b _).choose_spec.1 hv (number_surj b _).choose_spec.2

private def shiftBlock (b : Fin 2) (σ : Equiv.Perm Col) (i : Block) :=
  let v := inverseBlock b i
  blockNumber b (v.1,σ v.2)

private lemma avoids (b : Fin 2) (σ : Equiv.Perm Col) (h : σ 0 = 0)
    (v : Fin 2 × Col) (hv : v ≠ (b,0)) : (v.1,σ v.2) ≠ (b,0) := by
  intro he
  exact hv (Prod.ext (Prod.mk.inj he).1
    (σ.injective ((Prod.mk.inj he).2.trans h.symm)))

private lemma shift_inverse (b : Fin 2) (σ : Equiv.Perm Col) (h : σ 0 = 0) (i : Block) :
    shiftBlock b σ.symm (shiftBlock b σ i) = i := by
  have hn : inverseBlock b i ≠ (b,0) := (number_surj b i).choose_spec.1
  simp only [shiftBlock,number_left b _ (avoids b σ h _ hn),Equiv.symm_apply_apply,Prod.mk.eta]
  exact (number_surj b i).choose_spec.2

def blockPerm (b : Fin 2) (σ : Equiv.Perm Col) (h : σ 0 = 0) : Equiv.Perm Block where
  toFun := shiftBlock b σ
  invFun := shiftBlock b σ.symm
  left_inv := shift_inverse b σ h
  right_inv := shift_inverse b σ.symm (σ.symm_apply_eq.mpr h.symm)

lemma blockPerm_apply (b : Fin 2) (σ : Equiv.Perm Col) (h : σ 0 = 0) (v : Fin 2 × Col)
    (hv : v ≠ (b,0)) :
    blockPerm b σ h (blockNumber b v) = blockNumber b (v.1,σ v.2) := by
  change shiftBlock _ _ _ = _
  simp only [shiftBlock,number_left b v hv]

def Reorder.ofPerm (F : Frame) (τ : Equiv.Perm Row) (σ : Equiv.Perm Col)
    (hb : ∀ r, branch (τ r) = branch r) (hr : τ F.r = F.r)
    (h0 : σ 0 = 0) (hc : σ F.c = F.c) : Reorder F where
  rows := τ
  cols := σ
  blocks := blockPerm F.b σ h0
  side := hb
  active z := by
    have he (i : Row) : τ i = F.r ↔ i = F.r :=
      (congrArg (fun x => τ i = x) hr.symm).to_iff.trans τ.injective.eq_iff
    have ha (c : Col) : σ c = 0 ↔ c = 0 :=
      (congrArg (fun x => σ c = x) h0.symm).to_iff.trans σ.injective.eq_iff
    have ht (c : Col) : σ c = F.c ↔ c = F.c :=
      (congrArg (fun x => σ c = x) hc.symm).to_iff.trans σ.injective.eq_iff
    rcases z with ⟨i,c⟩
    simp only [Frame.active,cells,mem_filter,mem_univ,hb,Ne,Prod.mk.injEq,he,ha,ht]
  block z hz := by
    have hv : (branch z.1,z.2) ≠ (F.b,0) := (mem_filter.mp hz).2.1
    rw [Frame.block,hb,Frame.block,blockPerm_apply _ _ _ _ hv]

end
end OddCoverShape
#print axioms OddCoverShape.Reorder.ofPerm
