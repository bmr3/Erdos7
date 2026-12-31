import MiddleParts21
import HighInterior21

/-! The zero-zero layer of the low middle invoice. No maximum over
free rows or columns remains in this layer. The first mark contributes
the linear part above one hit and the extra unit can be charged to a
cell with at least one hit. -/
namespace OddCoverPrefix21.Corner
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverAxes OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverVectors OddCoverDirect20
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
set_option Elab.async false
attribute [local irreducible] vectorMiddle totals pairedMain18 words

lemma total_support (F : Frame) (q : Quad) (w : Weight) (l : List Grid) :
    total l (fun z => w z * (q.score F z-1)) =
      total (l.filter fun z => 1 < q.score F z) (fun z => w z * (q.score F z-1)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases h : 1 < q.score F z
    · simp only [List.filter_cons,decide_eq_true_eq,h,if_true]
      exact congrArg (w z * (q.score F z-1) + ·) ih
    · simp only [List.filter_cons,decide_eq_true_eq,h,if_false]
      change w z * (q.score F z-1) + _ = _
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt h),mul_zero,zero_add]
      exact ih

lemma cell_mem {F : Frame} {z : Grid} (hz : z ∈ F.active) : z ∈ cellsOf F :=
  List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,
    decide_eq_true_eq.mpr (mem_filter.mp hz).2⟩

lemma zero_load (F : Frame) (q : Quad) (z : Grid) :
    base F q.1 0 0 q.2 z = 1 + q.score F z := by
  simp only [base,Quad.score,zero_add,add_assoc]

lemma zero_candidate (F : Frame) (q : Quad) (l p : Cube) (P : Price)
    (hp : ∀ z ∈ F.active, ∀ n, P z n = 216196296 * (n-2)) :
    candidate F (weighted (leadingSite F l) 0 (vertexCode p) P 0 0) q.1 0 0 q.2 ≤
      216196296 * fast F q l p := by
  let w := weight F l p
  have hw (z : Grid) (hz : z ∈ F.active) (n : ℕ) :
      weighted (leadingSite F l) 0 (vertexCode p) P 0 0 z n = 216196296 * (w z * (n-2)) := by
    simp only [weighted,OddCoverInteger.scale,hp z hz,Equiv.symm_apply_apply,numX,numY,
      x6,y20,leadingSite,lt_self_iff_false,Nat.not_lt_zero,false_and,if_false,add_zero,w,weight]
    ring
  rw [fast,mul_add]
  refine Nat.add_le_add ?_ ?_
  · have hv := total_bound F (fun z => w z * (q.score F z-1))
    rw [total_support F q w] at hv
    refine le_trans ?_ (Nat.mul_le_mul_left 216196296 hv)
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    rw [hw z hz,zero_load,show 1 + q.score F z - 2 = q.score F z - 1 by omega]
  · refine Finset.sup_le fun z hz => ?_
    rw [jump,hw z hz,hw z hz,zero_load]
    by_cases h : 0 < q.score F z
    · have hm : z ∈ hot F q :=
        List.mem_filter.mpr ⟨cell_mem hz,decide_eq_true_eq.mpr h⟩
      have hb : w z ≤ tableMax (hot F q) w := tableMax_le.mp le_rfl z hm
      rw [← Nat.mul_sub,← Nat.mul_sub,
        show 1 + q.score F z + (0+1)*(0+1) - 2 - (1+q.score F z-2) = 1 by omega,mul_one]
      exact Nat.mul_le_mul_left _ hb
    · simp [show q.score F z = 0 by omega]

def pick (a : Entry) := words.find? fun pair => pair.1 == a.info.key

theorem all_keys : vectorMiddle.all (fun a => (pick a).isSome) = true := by decide +kernel

def charge (a : Entry) (p : Cube) :=
  up (216196296 * (draw a p)) 120
where
  draw (a : Entry) (p : Cube) :=
    (((pick a).getD (0,0)).2 >>> (10*(vertexCode p).val)) &&& 1023

lemma amount {a : Entry} (ha : a ∈ vectorMiddle) (p : Cube) :
    fast (shapeOf a) (markOf a) (leadOf a) p = charge.draw a p := by
  obtain ⟨pair,hp⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all_keys a ha)
  change pick a = some pair at hp
  have ht := hp
  unfold pick at ht
  have hm : pair ∈ words := List.mem_of_find?_eq_some ht
  have hk' := List.find?_some ht
  have hk : pair.1 = a.info.key := beq_iff_eq.mp hk'
  have he := List.all_eq_true.mp words_ok pair hm
  have hw := List.all_eq_true.mp he (vertexCode p).val (List.mem_range.mpr (vertexCode p).isLt)
  rw [beq_iff_eq,hk,site_decode16] at hw
  rw [charge.draw,hp]
  exact hw

theorem corner_bound {a : Entry} (ha : a ∈ vectorMiddle) (p : Cube) :
    (split (site a) (tariff a) (markOf a)).corners p ≤ charge a p := by
  change 0 + OddCoverInteger.first (site a) 0 (vertexCode p) (tariff a) (markOf a) 0 0 ≤ _
  rw [zero_add,first_projection,charge,← amount ha p]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (zero_candidate _ _ _ _ _ (centered a)) 120) 1)

def boundary (a : Entry) (p : Cube) :=
  let B := split (site a) (tariff a) (markOf a)
  charge a p + B.rows p.1 + B.cols p.2

theorem edge_bound {a : Entry} (ha : a ∈ vectorMiddle) (p : Cube) :
    edge (site a) (tariff a) (markOf a) p ≤ boundary a p :=
  Nat.add_le_add (Nat.add_le_add (corner_bound ha p) le_rfl) le_rfl

def bill (a : Entry) (p : Cube) :=
  let P := knobs a
  let q := markOf a
  let A := priceTable (directRule18 (shapeOf a) q) P rates16
  let M := massTable rates16 (used (shapeOf a) P)
  let k := vertexCode p
  min (boundary a p + credit a)
      (secondSum (site a) 0 12 9 k A.low q) + High.highBill a p +
    (∑ r, peakN (site a) 0 12 9 k (A.rest r)) + tailBill (shapeOf a).active.card 12 9 M

theorem bound {a : Entry} (ha : a ∈ vectorMiddle) (p : Cube) :
    High.both a p ≤ bill a p :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (min_le_min (Nat.add_le_add (edge_bound ha p) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl

def Remaining21 : Prop :=
  ∀ a ∈ vectorMiddle, ∀ i ∈ keep a (source a), ∀ v : VertY,
    bill a (i,v) ≤ OddCoverDirect20.classCap a (source a) i v

theorem sufficient (h : Remaining21) : High.Both21 :=
  fun a ha i hi v => (bound ha (i,v)).trans (h a ha i hi v)

end
end OddCoverPrefix21.Corner
#print axioms OddCoverPrefix21.Corner.corner_bound
#print axioms OddCoverPrefix21.Corner.sufficient
