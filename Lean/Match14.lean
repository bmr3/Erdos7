import Pool14
import Reserve13

namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def shapeNo (b : Fin 2) (r : Row) (c : Col) : ℕ :=
  if b = 0 then (if r = 0 then 5 else if c = 0 then 0 else 1)
  else if r = 2 then 4 else if c = 0 then 2 else 3

def indexNo (b : Fin 2) (r : Row) (c : Col) (z : Grid) : ℕ :=
  let k := shapeNo b r c
  let i := if b = 0 then
      (if z.1.val < 2 then 3*z.1.val + z.2.val - 1 else 4*z.1.val + z.2.val - 2)
    else (if z.1.val < 2 then 4*z.1.val + z.2.val else 3*z.1.val + z.2.val + 1)
  if i < hole k then i else i-1

theorem coords : ∀ b r c, (b,r,c) ∈ forms → ∀ z ∈ cells b r c,
    indexNo b r c z < size (shapeNo b r c) ∧
    cell (shapeNo b r c) (indexNo b r c z) =
      (z.1.val,z.2.val,(blockNumber b (branch z.1,z.2)).val) := by decide +kernel

theorem size_match : ∀ b r c, (b,r,c) ∈ forms →
    (cells b r c).card = size (shapeNo b r c) := by decide +kernel

def Frame.shape (F : Frame) := shapeNo F.b F.r F.c
def Frame.idx (F : Frame) := indexNo F.b F.r F.c

variable {F : Frame} {e : Entry} {row : ℕ}

theorem Frame.idx_spec (F : Frame) (z : Grid) (hz : z ∈ F.active) :
    F.idx z < size F.shape ∧ cell F.shape (F.idx z) = (z.1.val,z.2.val,(F.block z).val) :=
  coords _ _ _ F.form z hz

theorem Frame.idx_inj (F : Frame) {z w : Grid} (hz : z ∈ F.active) (hw : w ∈ F.active)
    (h : F.idx z = F.idx w) : z = w := by
  have he := (F.idx_spec z hz).2
  rw [h,(F.idx_spec w hw).2] at he
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (Fin.ext he.1.symm) (Fin.ext he.2.1.symm)

theorem Frame.idx_sum (F : Frame) (g : ℕ → ℕ) :
    ∑ z ∈ F.active, g (F.idx z) = ∑ k ∈ range (size F.shape), g k := by
  have hs : F.active.image F.idx = range (size F.shape) := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun z hz => mem_range.mpr (F.idx_spec z hz).1
    · rw [card_range,card_image_of_injOn (fun _ hz _ hw => F.idx_inj hz hw)]
      exact (size_match _ _ _ F.form).ge
  rw [← hs,sum_image (fun _ hz _ hw => F.idx_inj hz hw)]

def Site.Matches (S : Site F) (s : ℕ) (e : Entry) : Prop :=
  e.shape = F.shape ∧ e.first = (vertexCode (S.row,S.col,S.bl)).val ∧
    e.h = (if 0 < s then F.idx S.cutX else 17) ∧
    e.l = (if 1 < s then F.idx S.cutY else 17)

private lemma unpack (i : Row) (j : VertY) :
    (vertexCode (i,j)).val / 28 = i.val ∧ ((vertexCode (i,j)).val / 7) % 4 = j.1.val ∧
      (vertexCode (i,j)).val % 7 = j.2.val := by
  rw [vertexCode_val]
  omega

lemma Frame.idx_lt (F : Frame) (z : Grid) (hz : z ∈ F.active) : F.idx z < 17 := by
  exact (F.idx_spec z hz).1.trans_le (by unfold size; split <;> decide)

private lemma flag (P : Prop) [Decidable P] (a z : Grid) (ha : a ∈ F.active) (hz : z ∈ F.active) :
    ((if P then F.idx a else 17) = F.idx z) ↔ P ∧ a = z := by
  by_cases h : P
  · simp [h, show F.idx a = F.idx z ↔ a = z from
      ⟨F.idx_inj ha hz,congrArg F.idx⟩]
  · simp [h,(F.idx_lt z hz).ne']

variable {S : Site F} {s : ℕ}

lemma Site.penalty_match (h : S.Matches s e) : penalty e = 1000 * cost s := by
  obtain ⟨_,_,hx,hy⟩ := h
  have ex := F.idx_lt _ S.inX
  have ey := F.idx_lt _ S.inY
  unfold penalty cost
  rw [hx,hy]
  simp only [beq_iff_eq]
  split_ifs <;> omega

lemma Site.x_match (h : S.Matches s e) (i : Row) (j : VertY) (z : Grid) (hz : z ∈ F.active) :
    (x e (vertexCode (i,j)).val (F.idx z) : ℝ) = 6 * S.vx s z i := by
  obtain ⟨he,hf,hx,hy⟩ := h
  simp only [x,he,hf,hx,(F.idx_spec z hz).2,beq_iff_eq,(unpack _ _).1,
    flag _ _ _ S.inX hz, Site.vx,Site.horizontal,OddCoverClip.horizontal,
    xInd,decide_eq_true_eq,Fin.val_inj]
  push_cast
  simp only [eq_comm (a:=z.1)]
  ring

lemma Site.y_match (h : S.Matches s e) (i : Row) (j : VertY) (z : Grid) (hz : z ∈ F.active) :
    (y e (vertexCode (i,j)).val (F.idx z) : ℝ) = 20 * S.vy s z j := by
  obtain ⟨he,hf,hx,hy⟩ := h
  simp only [y,he,hf,hy,(F.idx_spec z hz).2,beq_iff_eq,(unpack _ _).2.1,(unpack _ _).2.2,
    flag _ _ _ S.inY hz, Site.vy,Site.vertical,OddCoverClip.vertical,
    cInd,bInd,decide_eq_true_eq,Fin.val_inj]
  push_cast
  simp only [eq_comm (a:=z.2),eq_comm (a:=F.block z)]
  ring

end
end OddCoverShape
#print axioms OddCoverShape.Site.x_match
#print axioms OddCoverShape.Site.y_match
