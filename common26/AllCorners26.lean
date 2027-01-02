import CCBatch26x0
import CCBatch26x1
import CCBatch26x2
import CCBatch26x3
import CCBatch26x4
import CCBatch26x5
import Complete24
import CornerMax26

namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 26000000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns primary

theorem add_checked {xs : List Entry} {ys : List (List Entry)}
    (h : xs.all check = true) (h' : ∀ zs ∈ ys, ∀ e ∈ zs, CornerBound e) :
    ∀ zs ∈ xs::ys, ∀ e ∈ zs, CornerBound e := by
  intro zs hz
  rcases List.mem_cons.mp hz with rfl|r
  · exact fun e he => check_sound (List.all_eq_true.mp h e he)
  · exact h' zs r

theorem all_corners : ∀ xs ∈ CommonData, ∀ e ∈ xs, CornerBound e := by
  unfold CommonData
  apply add_checked verified000
  apply add_checked verified001
  apply add_checked verified002
  apply add_checked verified003
  apply add_checked verified004
  apply add_checked verified005
  apply add_checked verified006
  apply add_checked verified007
  apply add_checked verified008
  apply add_checked verified009
  apply add_checked verified010
  apply add_checked verified011
  apply add_checked verified012
  apply add_checked verified013
  apply add_checked verified014
  apply add_checked verified015
  apply add_checked verified016
  apply add_checked verified017
  apply add_checked verified018
  apply add_checked verified019
  apply add_checked verified020
  apply add_checked verified021
  apply add_checked verified022
  apply add_checked verified023
  simp

theorem all_planes :
    CommonData.all (fun xs => xs.all (fun e => decide (plane e.tag < 39))) = true := by
  decide +kernel

def idPlane (e : Entry) := (⟨plane e.tag % 39,Nat.mod_lt _ (by decide)⟩ : Fin 39)

def Remaining (e : Entry) (q : Quad) : Prop :=
  let p := decodeV16 e.key
  let i := idPlane e
  let f := commonAt e.g (rate e.g (lane i) p) q
  let a := jointEdge e.g p i q
  let z := piece e.amounts (quadIndex q)
  rowSum f ≤ z 1 ∧ columnSum a ≤ z 2 ∧ insideSum f ≤ z 3

theorem reduce_all {xs : List Entry} (hx : xs ∈ CommonData)
    {e : Entry} (he : e ∈ xs) (q : Quad) (h : Remaining e q) : JointPieces e q := by
  have hlt : plane e.tag < 39 := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp all_planes xs hx) e he)
  have hi : plane e.tag = (idPlane e).val := (Nat.mod_eq_of_lt hlt).symm
  exact joint_from_three (all_corners xs hx e he) hi h

theorem marked_from_three {xs : List Entry} (hx : xs ∈ CommonData)
    {e : Entry} (he : e ∈ xs) (q : Quad) (h : Remaining e q) :
    markedBill e.g (primary e.tag e.g e.key) q ≤ bill e.amounts (quadIndex q) :=
  joint_piece_bound (allCommon xs hx e he) (reduce_all hx he q h)
end
end CommonCorner26
#print axioms CommonCorner26.all_corners
#print axioms CommonCorner26.reduce_all
#print axioms CommonCorner26.marked_from_three
