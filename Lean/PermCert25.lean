import Symmetry25

/-! A witness stores the forward and inverse permutations in base 16.
The verifier evaluates the actual frame and the actual discount of every cell. -/
namespace OddCoverSymmetry25
open OddCoverGroups OddCoverShape OddCoverRows18
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

def permAt {n : ℕ} (w offset : ℕ) (i : Fin n) : Fin n :=
  ⟨((w >>> (4*(offset+i.val))) % 16) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def invertible (n w o : ℕ) : Bool :=
  decide (∀ i : Fin n, permAt w (o+16) (permAt w o i) = i ∧
    permAt w o (permAt w (o+16) i) = i)

def asEquiv (n w o : ℕ) (h : invertible n w o = true) : Fin n ≃ Fin n where
  toFun := permAt w o
  invFun := permAt w (o+16)
  left_inv := fun i => ((of_decide_eq_true h) i).1
  right_inv := fun i => ((of_decide_eq_true h) i).2

def present (F : Frame) (i : Row) (c : Col) : Prop :=
  (branch i,c) ≠ (F.b,0) ∧ (i,c) ≠ (F.r,F.c)
instance (F : Frame) (i : Row) (c : Col) : Decidable (present F i c) := by
  unfold present
  infer_instance

lemma present_iff (F : Frame) (i : Row) (c : Col) :
    present F i c ↔ (i,c) ∈ F.active := by
  simp [present, Frame.active, cells]

def preserves (g w : ℕ) : Bool :=
  let F := frame16 (g/560)
  decide (∀ i : Row, branch (permAt w 0 i) = branch i ∧
    ∀ c : Col, let r := permAt w 0 i
               let s := permAt w 5 c
               (present F r s ↔ present F i c) ∧
               (present F i c → F.block (r,s) = permAt w 9 (F.block (i,c))) ∧
               mass g r s = mass g i c)
def permPlace (w : ℕ) (p : Places) : Places :=
  (permAt w 0 p.1,permAt w 5 p.2.1,permAt w 9 p.2.2)
def passes (g j k w : ℕ) : Bool :=
  if j == k then true else
    invertible 5 w 0 && invertible 4 w 5 && invertible 7 w 9 &&
    preserves g w && (permPlace w (decodeV16 j) == decodeV16 k)

def trivialAction (g : ℕ) : Action g where
  rows := .refl _
  cols := .refl _
  blocks := .refl _
  side := fun _ => rfl
  active := fun _ _ => Iff.rfl
  block := fun _ _ _ => rfl
  mass := fun _ _ => rfl

def Related (g j k : ℕ) : Prop :=
  ∃ T : Action g, T.move (decodeV16 j) = decodeV16 k

theorem passes_sound {g j k w : ℕ} (h : passes g j k w = true) : Related g j k := by
  unfold passes at h
  split at h
  · next eq => exact ⟨trivialAction g, congrArg decodeV16 (eq_of_beq eq)⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hr,hc⟩,hb⟩,ha⟩,he⟩ := h
  unfold preserves at ha
  have v := of_decide_eq_true ha
  let T : Action g := {
    rows := asEquiv 5 w 0 hr
    cols := asEquiv 4 w 5 hc
    blocks := asEquiv 7 w 9 hb
    side := fun i => (v i).1
    active := fun i c => (present_iff ..).symm.trans (((v i).2 c).1.trans (present_iff ..))
    block := fun i c hx => ((v i).2 c).2.1 ((present_iff ..).mpr hx)
    mass := fun i c => ((v i).2 c).2.2 }
  exact ⟨T,he⟩

end
end OddCoverSymmetry25
#print axioms OddCoverSymmetry25.passes_sound
