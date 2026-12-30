import Marks14

/-! The pointwise leading load is bounded simultaneously with the
choice of the four marks and a single distinguished cell for 45n. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

def Quad.score (q : Quad) (F : Frame) (z : Grid) : ℕ :=
  (if q.1 = branch z.1 then 1 else 0) +
  (if q.2.1 = z.1 then 1 else 0) +
  (if q.2.2.1 = z.2 then 1 else 0) +
  (if q.2.2.2 = F.block z then 1 else 0)

lemma Quad.score_le (q : Quad) (F : Frame) (z : Grid) : q.score F z ≤ 4 := by
  unfold Quad.score
  split_ifs <;> decide

def leadingHits (d t : Table n) (w : Tail7) (p : Point) :=
  univ.filter fun k => tail7 d k = w ∧ Anchor d t p.1 p.2 k ∧ d k 0 ≤ 2 ∧ d k 1 ≤ 1

private def labelIf (a b : ℕ) (P : Prop) : Finset Point :=
  if P then {(a,b)} else ∅

private lemma labelIf_mem (a b : ℕ) (P : Prop) (x y : ℕ) :
    (x,y) ∈ labelIf a b P ↔ x = a ∧ y = b ∧ P := by
  unfold labelIf
  split <;> simp_all

private lemma labelIf_card (a b : ℕ) (P : Prop) [Decidable P] :
    (labelIf a b P).card = if P then 1 else 0 := by
  by_cases h : P <;> simp [labelIf,h]

private def labels (F : Frame) (q : Quad) (r z : Grid) : Finset Point :=
  {(0,0)} ∪ labelIf 1 0 (q.1 = branch z.1) ∪ labelIf 2 0 (q.2.1 = z.1) ∪
    labelIf 0 1 (q.2.2.1 = z.2) ∪ labelIf 1 1 (q.2.2.2 = F.block z) ∪ labelIf 2 1 (r = z)

private lemma labels_card (F : Frame) (q : Quad) (r z : Grid) :
    (labels F q r z).card ≤ 1 + q.score F z + if r = z then 1 else 0 := by
  have hu (a b c d e f : Finset Point) :
      (a ∪ b ∪ c ∪ d ∪ e ∪ f).card ≤ a.card + b.card + c.card + d.card + e.card + f.card := by
    have h1 := card_union_le a b
    have h2 := card_union_le (a ∪ b) c
    have h3 := card_union_le (a ∪ b ∪ c) d
    have h4 := card_union_le (a ∪ b ∪ c ∪ d) e
    have h5 := card_union_le (a ∪ b ∪ c ∪ d ∪ e) f
    omega
  unfold labels
  apply le_trans (hu _ _ _ _ _ _)
  simp only [card_singleton,labelIf_card,Quad.score,add_assoc]
  exact le_rfl

theorem CofactorMarks.load_bound (A : CofactorMarks F d t w) (hi : Function.Injective d)
    {z : Grid} (hz : z ∈ F.active) {p : Point} (hu : p.1 % 9 = F.row z.1)
    (hv : p.2 % 5 = F.col z.2) :
    (leadingHits d t w p).card ≤
      1 + A.quad.score F z + if A.atDepth 2 1 = z then 1 else 0 := by
  apply le_trans _ (labels_card F A.quad (A.atDepth 2 1) z)
  let g := fun k => (d k 0,d k 1)
  have hinj : Set.InjOn g (leadingHits d t w p : Set (Fin n)) := by
    intro i hi' j hj h
    change i ∈ leadingHits d t w p at hi'
    change j ∈ leadingHits d t w p at hj
    exact label_inj hi ((mem_filter.mp hi').2.1.trans (mem_filter.mp hj).2.1.symm)
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← card_image_of_injOn hinj]
  apply card_le_card
  apply image_subset_iff.mpr
  intro k hk
  obtain ⟨h,hk,hx,hy⟩ := (mem_filter.mp hk).2
  have ha : AtLabel F d t w (d k 0) (d k 1) z := ⟨k,_,_,h,rfl,rfl,hu,hv,hk⟩
  obtain ⟨h1,h2,h3,h4⟩ := A.lead hz ha
  have h5 (i : d k 0 = 2) (j : d k 1 = 1) : A.atDepth 2 1 = z := by
    rw [i,j] at ha
    exact (A.agrees _ _ z hz ha).cell le_rfl le_rfl
  simp only [labels,g,mem_union,mem_singleton,Prod.mk.injEq,labelIf_mem]
  rcases (show d k 0 = 0 ∨ d k 0 = 1 ∨ d k 0 = 2 by omega) with hx'|hx'|hx' <;>
    rcases (show d k 1 = 0 ∨ d k 1 = 1 by omega) with hy'|hy' <;>
    simp only [hx',hy'] at * <;> simp_all

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.load_bound
