import RowEval21
import RowOffer21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
attribute [local irreducible] price tag offer result valid maps18 plain19

lemma rowScore_slots (g : ℕ) (b : Fin 2) (s : Places) (i : ℕ) (hi : i < size) :
    slot (rowScore g b s) i < 21*M ∧
    slot (rowScore g b s) i = (∑ z, slot (rowField g b s z).1 i) +
      univ.sup (fun z => slot (rowField g b s z).2 i) := by
  have hsum := sum_slots grid grid_ok.2.2.le (fun z => (rowField g b s z).1)
    (fun z => (row_small _ _ (pattern_le g b s z) z.1.isLt).1)
  have hmax := max_slots M (by decide) (by decide) grid (fun z => (rowField g b s z).2)
    (fun z => (row_small _ _ (pattern_le g b s z) z.1.isLt).2)
  have hu (t : ℕ) (ht : t < size) :
      slot (grid.map fun z => (rowField g b s z).1).sum t +
      slot (maximum grid fun z => (rowField g b s z).2) t < 21*M := by
    have hm := hmax.1 t ht
    have ha := (hsum t ht).1
    rw [grid_ok.2.2] at ha
    exact (Nat.add_lt_add_of_le_of_lt ha hm).trans_le (by decide : 20*M + M ≤ 21*M)
  have ha := slot_add (x:=(grid.map fun z => (rowField g b s z).1).sum)
    (y:=maximum grid fun z => (rowField g b s z).2)
    (i:=i) (fun j hj => (hu j (hj.trans_lt hi)).trans (by decide))
  constructor
  · exact ha.trans_lt (hu i hi)
  · refine ha.trans ?_
    rw [(hsum i hi).2,hmax.2 i hi,← List.sum_toFinset _ grid_ok.1,grid_ok.2.1]

theorem rowOpt_slots (g : ℕ) (b : Fin 2) :
    Bounded (rowOpt g b) (21*M) ∧ ∀ i < size, slot (rowOpt g b) i =
      (rowMarks g).toFinset.sup (fun s => slot (rowScore g b s) i) :=
  max_slots (21*M) (by decide) (by decide) (rowMarks g) (rowScore g b)
    (fun s i hi => (rowScore_slots g b s i hi).1)

def rowCharge (r : Profile15) (g : ℕ) (y : Row) (v : ℕ) :=
  let F := frame16 (g/560)
  weighted (leadingSite F (y,0,0)) 0 (vertexCode (y,0,0)) (terms g r) 0 (v+1)

theorem row_actual (r : Profile15) (g : ℕ) (y : Row) (v : ℕ) (hv : v < 8)
    (b : Fin 2) (s : Places) (z : Grid) :
    let F := frame16 (g/560)
    let P := rowCharge r g y v
    let x := base F b 0 (v+1) s
    let D := (0+1)*(v+1+1)
    let t := rowField g b s z
    OddCoverRows18.val F P x z = 4 * slot t.1 (lane r y.val v) ∧
    bonus F P x D z = 4 * slot t.2 (lane r y.val v) := by
  let F := frame16 (g/560)
  let e := if b = branch z.1 then 1 else 0
  let f := if s.1 = z.1 then 1 else 0
  let k := (if s.2.1 = z.2 then 1 else 0) + (if s.2.2 = F.block z then 1 else 0)
  let a := mass g z.1 z.2
  let n := 1+e+f+k*(v+2)
  let D := v+2
  have he : e ≤ 1 := by unfold e; split <;> decide
  have hf : f ≤ 1 := by unfold f; split <;> decide
  have hk : k ≤ 2 := by unfold k; split_ifs <;> decide
  have ha : a ∈ choices := (mass_cases g _ _).1
  have hn : n ≤ 32 := by
    have h2 := Nat.mul_le_mul hk (show v+2 ≤ 9 by omega)
    unfold n
    omega
  have hd : D ≤ 108 := by omega
  have hx : base F b 0 (v+1) s z = n := by
    simp only [base,n,e,f,k,ite_mul,one_mul,zero_mul,add_mul]
    split_ifs <;> omega
  let c := if y.val = z.1.val then 1 else 4
  have ht : slot (rowField g b s z).1 (lane r y.val v) = c * slot (price a n) (tag r) ∧
      slot (rowField g b s z).2 (lane r y.val v) =
      c * (slot (price a (n+D)) (tag r) - slot (price a n) (tag r)) :=
    row_ok e f k a v _ _ he hf hk ha hv z.1.isLt y.isLt _ (tag_lt r)
  rw [price_eq r a ha n (by omega),price_eq r a ha (n+D) (by omega)] at ht
  have hc (m : ℕ) : cell F (rowCharge r g y v) z m = (4*c) * curve r a m := by
    have hq := congrFun (scaled_eq g r (y,0,0) 0 (v+1) z.1 z.2) m
    have hh : factor F (y,0,0) 0 (v+1) z = 4*c := by
      simp only [factor,topX,topY,rowUnit,c,Fin.val_inj]
      split <;> decide
    exact hq.trans (congrArg (fun l => l * curve r a m) hh)
  let x := base F b 0 (v+1) s
  change OddCoverRows18.val F (rowCharge r g y v) x z = _ ∧ bonus F (rowCharge r g y v) x _ z = _
  have hval : OddCoverRows18.val F (rowCharge r g y v) x z = cell F (rowCharge r g y v) z n := by
    rw [← hx]; rfl
  have hg : bonus F (rowCharge r g y v) x ((0+1)*(v+1+1)) z =
      cell F (rowCharge r g y v) z (n+D) - cell F (rowCharge r g y v) z n := by
    rw [← hx]
    unfold bonus onGrid jump cell
    split <;> simp [x,D]
  rw [hval,hg,hc,hc,ht.1,ht.2]
  simp only [← Nat.mul_assoc, Nat.mul_sub, and_self]

theorem rowScore_actual (r : Profile15) (g : ℕ) (y : Row) (v : ℕ) (hv : v < 8)
    (b : Fin 2) (s : Places) :
    candidate (frame16 (g/560)) (rowCharge r g y v) b 0 (v+1) s =
      4 * slot (rowScore g b s) (lane r y.val v) := by
  rw [(rowScore_slots g b s _ (lane_lt (show y.val < 11 by omega) hv)).2,Nat.left_distrib,
    Finset.mul_sum,dist_sup]
  simp only [candidate,total_grid,grid_bonus]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun z _ => (row_actual r g y v hv b s z).1)) ?_
  exact congrArg (fun f : Grid → ℕ => univ.sup f) (funext fun z => (row_actual r g y v hv b s z).2)

end
end OddCoverBatch21
#print axioms OddCoverBatch21.rowScore_actual
