import VerticalBound27
import Schedule27

namespace Common27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset Vertical27 CommonCorner26
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 38000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns OddCoverSum21.select

theorem rowCredit {w : Test} {T : Book} (h : Vertical27.good T w = true)
    (ht : correct T = true) (i : Fin 39) (p : Places) (hp : w.x = p.1)
    (q : Quad) (hb : q.1 = w.b) (hr : q.2.1 = w.r) :
    rowSum (commonAt w.g (rate w.g (lane i) p) q) + total w q.2 i.val ≤
      rowSum (freeAt w.g (rate w.g (lane i) p) q.1) := by
  unfold total rowSum
  rw [← List.sum_toFinset _ (List.nodup_range)]
  rw [show (List.range 8).toFinset = range 8 by ext; simp,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj => deduct h ht (mem_range.mp hj) i p hp q hb hr

theorem rowAndInside {w : Test} {T : Book} (h : Vertical27.good T w = true)
    (ht : correct T = true) {e a : Entry} {x : ℕ} (q : Quad)
    (hx : (decodeV16 x).1 = (decodeV16 e.key).1)
    (hw : w.g = e.g) (hp : w.x = (decodeV16 e.key).1)
    (hb : q.1 = w.b) (hr : q.2.1 = w.r)
    (htg : a.tag = e.tag) (hg : a.g = e.g) (hsx : SplitPieces a x q.1) :
    let f := commonAt e.g (primary e.tag e.g e.key) q
    rowSum f + insideSum f + total w q.2 (plane e.tag) ≤ piece a.amounts x 12 := by
  have h0 := getX hsx
  rw [htg,hg] at h0
  obtain ⟨i,hi,_⟩ := hsx
  rw [htg] at hi
  have h1 := rowCredit h ht i (decodeV16 e.key) hp q hb hr
  rw [hw,← at_plane hi] at h1
  have free (u j : ℕ) : freeAt e.g (primary e.tag e.g e.key) q.1 u (j+1) =
      freeAt e.g (primary e.tag e.g x) q.1 u (j+1) := by
    unfold freeAt
    rw [sameX _ _ _ _ hx]
  have he : rowSum (freeAt e.g (primary e.tag e.g e.key) q.1) =
      rowSum (freeAt e.g (primary e.tag e.g x) q.1) :=
    Finset.sum_congr rfl fun j _ => free _ j
  rw [he] at h1
  dsimp only
  rw [hi,Nat.add_right_comm]
  apply le_trans _ h0
  refine Nat.add_le_add h1 (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ => ?_)
  exact (marked_le_freeAt _ _ _ _ _).trans (free _ j).le

theorem acrossV {w : Test} {T : Book} (h : Vertical27.good T w = true)
    (ht : correct T = true) {e a : Entry} {x y : ℕ} (q : Quad)
    (hx : (decodeV16 x).1 = (decodeV16 e.key).1)
    (hy : (decodeV16 y).2 = (decodeV16 e.key).2)
    (hw : w.g = e.g) (hp : w.x = (decodeV16 e.key).1)
    (hb : q.1 = w.b) (hr : q.2.1 = w.r)
    (htg : a.tag = e.tag) (hg : a.g = e.g)
    (hsx : SplitPieces a x q.1) (hsy : SplitPieces a y q.1) :
    secondPart e q + total w q.2 (plane e.tag) ≤ amount a x y := by
  let f := commonAt e.g (primary e.tag e.g e.key) q
  have h1 := rowAndInside h ht q hx hw hp hb hr htg hg hsx
  have hc : columnSum (fun u => f u 0) ≤
      ((List.range 11).map (fun u => piece a.amounts y (u+1))).sum := by
    have h₀ := getY hsy
    rw [htg,hg] at h₀
    rw [← List.sum_toFinset _ (List.nodup_range)]
    rw [show (List.range 11).toFinset = range 11 by ext; simp]
    refine Finset.sum_le_sum fun u hu => ?_
    exact (byY e.g e.tag _ _ hy q u).trans (h₀ _ (Nat.succ_lt_succ (mem_range.mp hu)))
  change rowSum f + columnSum (fun u => f u 0) + insideSum f + _ ≤ _
  rw [Nat.add_right_comm (rowSum f),Nat.add_right_comm]
  exact Nat.add_le_add h1 hc

def applicable (w : Test) (e a : Entry) (x y : ℕ) (q : Quad) :=
  decide (x < 140) && decide (y < 140) &&
  ((decodeV16 x).1 == (decodeV16 e.key).1) &&
  ((decodeV16 y).2 == (decodeV16 e.key).2) &&
  agrees e a x y q.1.val && (w.g == e.g) &&
  (w.x == (decodeV16 e.key).1) && (q.1 == w.b) && (q.2.1 == w.r) &&
  decide (piece e.amounts (quadIndex q) 0 + amount a x y ≤ room e + total w q.2 (plane e.tag))

theorem applyCredit {w : Test} {T : Book} (h : Vertical27.good T w = true)
    (ht : correct T = true) {e a : Entry} {x y k : ℕ} {q : Quad}
    {I : TableOfEntries} (hs : Splits I)
    (h0 : pick I k = some a) (testOK : applicable w e a x y q = true) : Due e q := by
  simp only [applicable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at testOK
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,tx⟩,ty⟩,ha⟩,hg⟩,hp⟩,hb⟩,hr⟩,hpay⟩ := testOK
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨htg,hg'⟩,hk⟩,hz⟩,hw⟩ := ha
  obtain ⟨xs,hxs,hm⟩ := pick_mem I h0
  have h1 := acrossV h ht q tx ty hg hp hb hr htg hg'
    (hs xs hxs a hm x hx hz q.1 hk) (hs xs hxs a hm y hy hw q.1 hk)
  unfold Due
  omega
end
end Common27
#print axioms Common27.applyCredit
