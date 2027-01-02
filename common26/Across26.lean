import Prune26
import CornerMax26

/-! Transfer the two subtotals of the 107 remaining layers independently.
For v>0 the column and block of the target play no role. For u>0 and
v=0 the row plays no role. This allows different unmasked source entries. -/
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns

def Splits (I : TableOfEntries) : Prop :=
  ∀ xs ∈ I, ∀ a ∈ xs, ∀ k < 140, digit a.aux k = 0 →
    ∀ b : Fin 2, a.key = b.val → SplitPieces a k b

lemma sameX (g t x j : ℕ) (hx : (decodeV16 x).1 = (decodeV16 j).1) (u v : ℕ) :
    primary t g j u (v+1) = primary t g x u (v+1) := by
  funext z n
  simp only [primary,rate,factor,OddCoverAxes.rowUnit,OddCoverAxes.topY,hx]

lemma sameY (g t y j : ℕ) (hy : (decodeV16 y).2 = (decodeV16 j).2) (u : ℕ) :
    primary t g j (u+1) 0 = primary t g y (u+1) 0 := by
  funext z n
  cases u <;> simp only [primary,rate,factor,OddCoverAxes.topX,OddCoverAxes.colUnit,hy]

def secondPart (e : Entry) (q : Quad) :=
  let f := commonAt e.g (primary e.tag e.g e.key) q
  rowSum f + columnSum (fun u => f u 0) + insideSum f

lemma byX (g t x j : ℕ) (hx : (decodeV16 x).1 = (decodeV16 j).1) (q : Quad) :
    let f := commonAt g (primary t g j) q
    let h := freeAt g (primary t g x) q.1
    rowSum f + insideSum f ≤ rowSum h + insideSum h := by
  have hh (u v : ℕ) : commonAt g (primary t g j) q u (v+1) ≤
      freeAt g (primary t g x) q.1 u (v+1) := by
    apply le_trans (marked_le_freeAt _ _ _ _ _)
    unfold freeAt
    rw [sameX g t x j hx]
  refine Nat.add_le_add (Finset.sum_le_sum fun v _ => hh 0 v) ?_
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hh (u+1) v

lemma byY (g t y j : ℕ) (hy : (decodeV16 y).2 = (decodeV16 j).2) (q : Quad)
    (u : ℕ) : commonAt g (primary t g j) q (u+1) 0 ≤
      freeAt g (primary t g y) q.1 (u+1) 0 := by
  apply le_trans (marked_le_freeAt _ _ _ _ _)
  unfold freeAt
  rw [sameY g t y j hy]

lemma getX {a : Entry} {x : ℕ} {b : Fin 2} (hx : SplitPieces a x b) :
    let f := freeAt a.g (primary a.tag a.g x) b
    rowSum f + insideSum f ≤ piece a.amounts x 12 := by
  obtain ⟨i,hi,_,h⟩ := hx
  rw [at_plane hi]
  exact h

lemma getY {a : Entry} {y : ℕ} {b : Fin 2} (hy : SplitPieces a y b) :
    ∀ u < 12, freeAt a.g (primary a.tag a.g y) b u 0 ≤ piece a.amounts y u := by
  obtain ⟨i,hi,h,_⟩ := hy
  intro u hu
  rw [at_plane hi,singleEdge_eq _ _ _ _ hu]
  exact h u hu

lemma across {e a : Entry} {x y : ℕ} (hx : (decodeV16 x).1 = (decodeV16 e.key).1)
    (hy : (decodeV16 y).2 = (decodeV16 e.key).2) (q : Quad)
    (ht : a.tag = e.tag) (hg : a.g = e.g) (hsx : SplitPieces a x q.1)
    (hsy : SplitPieces a y q.1) :
    secondPart e q ≤ amount a x y := by
  let f := commonAt e.g (primary e.tag e.g e.key) q
  have hb : rowSum f + insideSum f ≤ piece a.amounts x 12 := by
    have h₀ := getX hsx
    rw [ht,hg] at h₀
    exact (byX _ _ _ _ hx q).trans h₀
  have hp : columnSum (fun u => f u 0) ≤
      ((List.range 11).map (fun u => piece a.amounts y (u+1))).sum := by
    have h₀ := getY hsy
    rw [ht,hg] at h₀
    rw [← List.sum_toFinset _ (List.nodup_range)]
    rw [show (List.range 11).toFinset = range 11 by ext; simp]
    refine Finset.sum_le_sum fun u hu => ?_
    exact (byY e.g e.tag _ _ hy q u).trans (h₀ _ (Nat.succ_lt_succ (mem_range.mp hu)))
  change rowSum f + columnSum (fun u => f u 0) + insideSum f ≤ _
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hb hp

lemma reduce_source {I : TableOfEntries} (hs : Splits I)
    {e a : Entry} {x y b k : ℕ} (ha : pick I k = some a)
    (hx : x < 140) (hy : y < 140)
    (h₁ : (decodeV16 x).1 = (decodeV16 e.key).1)
    (h₂ : (decodeV16 y).2 = (decodeV16 e.key).2)
    (h₃ : agrees e a x y b = true) (q : Quad) (hb : q.1.val = b) :
    secondPart e q ≤ amount a x y := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h₃
  obtain ⟨⟨⟨⟨ht,hg⟩,hk⟩,hz⟩,hw⟩ := h₃
  obtain ⟨xs,hxs,hm⟩ := pick_mem I ha
  have h := hs xs hxs a hm
  exact across h₁ h₂ q ht hg (h x hx hz q.1 (hk.trans hb.symm))
    (h y hy hw q.1 (hk.trans hb.symm))

end
end CommonCorner26
#print axioms CommonCorner26.reduce_source
