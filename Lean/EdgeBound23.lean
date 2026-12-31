import Mathlib.Algebra.BigOperators.Ring.Finset
import LowEdges21
import EdgeCore23

/-! Comparison of both edge costs to the integer scan. The exceptional
first horizontal weight doubles both arguments of the ceiling. -/
namespace OddCoverEdgeBound23
open Finset OddCoverAxes OddCoverInteger OddCoverShape OddCoverGroups
  OddCoverCorners21 OddCoverPacked
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 25000
set_option Elab.async false
attribute [local irreducible] banks

def coord (F : Frame) : OddCoverEdge23.Shape := (F.b,F.r,F.c)

lemma grid_bound (F : Frame) (w : Weight) :
    ∑ z ∈ F.active, w z ≤ OddCoverEdge23.total (OddCoverEdge23.cells (coord F)) w :=
  OddCoverPrefix21.total_bound F w

lemma line_dom {n c : ℕ} {f h : Fin n → ℕ}
    (e : ∀ i, f i ≤ c * h i) : line f ≤ c * OddCoverEdge23.line h := by
  apply line_le.mpr
  intro i
  exact (e i).trans (Nat.mul_le_mul_left c (line_le.mp le_rfl i))

lemma col_dom {f h : Field3} {c : ℕ} (e : ∀ p, f p ≤ c * h p) (u : ℕ) (p : Cube) :
    project f (u+1) 0 p ≤ c * OddCoverEdge23.colProject h (u+1) p := by
  simp only [project,if_true,Nat.succ_ne_zero,if_false,OddCoverEdge23.colProject]
  exact (Nat.add_le_add (e p) (Nat.mul_le_mul_left (u+1)
    (line_dom (n:=5) (fun i => e (i,p.2))))).trans_eq (by ring)

lemma row_dom {f h : Field3} {c : ℕ} (e : ∀ p, f p ≤ c * h p) (v : ℕ) (p : Cube) :
    project f 0 (v+1) p ≤ c * OddCoverEdge23.rowProject h (v+1) p := by
  have hY (z : Fin 7) : mergeY f (p.1,p.2.1,z) ≤ c *
      OddCoverEdge23.line (fun y => h (p.1,y,z)) :=
    line_dom (n:=4) (fun y => e (p.1,y,z))
  have hZ : mergeZ f p ≤ c * OddCoverEdge23.line (fun z => h (p.1,p.2.1,z)) :=
    line_dom (n:=7) (fun z => e (p.1,p.2.1,z))
  have hYZ : mergeZ (mergeY f) p ≤ c * OddCoverEdge23.line (fun z =>
      OddCoverEdge23.line (fun y => h (p.1,y,z))) := line_dom hY
  simp only [project,if_true,Nat.succ_ne_zero,if_false,OddCoverEdge23.rowProject]
  exact (Nat.add_le_add (e p) (Nat.mul_le_mul_left (v+1)
    (Nat.add_le_add (Nat.add_le_add (hY p.2.2) hZ) (Nat.mul_le_mul_left (v+1) hYZ)))).trans_eq
      (by ring)

lemma scaled_sum (F : Frame) (c : ℕ) (w : Weight) :
    ∑ z ∈ F.active, c*w z ≤
    c*OddCoverEdge23.total (OddCoverEdge23.cells (coord F)) w := by
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (grid_bound F w)

def mult (c : ℕ) (w : Weight) : Weight := fun z => c*w z

lemma inter (F : Frame) (c : ℕ) (w : Weight) (q : Quad) :
    (hingeTable F (mult c w)).intercept q ≤
    c*OddCoverEdge23.offset (coord F) w q := by
  simp only [hingeTable,mult,Nat.mul_assoc]
  exact scaled_sum F c (fun z => w z * (q.score F z - 1))

lemma extra (F : Frame) (c : ℕ) (w : Weight) (q : Quad) (m t : ℕ)
    (h : ∀ z, w z ≤ m) :
    max ((hingeTable F (mult c w)).largest * (t-1))
      ((hingeTable F (mult c w)).touched q * t) ≤ c*m*t := by
  simp only [hingeTable,mult]
  apply max_le
  · exact Nat.mul_le_mul (Finset.sup_le (fun z _ => Nat.mul_le_mul_left c (h z))) (Nat.sub_le _ _)
  · apply Nat.mul_le_mul_right
    apply Finset.sup_le
    intro z _
    unfold touch
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (h z)

lemma row_term (F : Frame) (b : Fin 2) (i : Row) (v c : ℕ) (p : Cube) :
    (hingeTable F (mult c (OddCoverEdge23.rx i))).atMark b 0 v p ≤
      c * OddCoverEdge23.rowTerm (coord F) i b v p := by
  let w := OddCoverEdge23.rx i
  let H := hingeTable F (mult c w)
  have hc : H.col p.2.1 ≤ c*OddCoverEdge23.total (OddCoverEdge23.cells (coord F))
      (fun z => if p.2.1 = z.2 then w z else 0) := by
    apply le_trans _ (scaled_sum _ _ _)
    simp only [H,hingeTable,onCol,mult,mul_ite,mul_zero,le_refl]
  have hb : H.block p.2.2 ≤ c*OddCoverEdge23.total (OddCoverEdge23.cells (coord F))
      (fun z => if p.2.2 = F.block z then w z else 0) := by
    apply le_trans _ (scaled_sum _ _ _)
    simp only [H,hingeTable,onBlock,mult,mul_ite,mul_zero,le_refl]
  have hj := extra F c w (b,p) 4 (v+1) (fun _ => Nat.sub_le _ _)
  simp only [HingeTable.atMark,Nat.zero_mul,Nat.add_zero,zero_add,one_mul]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (inter F c w (b,p))
    (Nat.mul_le_mul_left v hc)) (Nat.mul_le_mul_left v hb)) hj).trans_eq ?_
  change _ = c * (OddCoverEdge23.offset (coord F) w (b,p) + v *
    (OddCoverEdge23.total (OddCoverEdge23.cells (coord F)) (fun z => if p.2.1 = z.2 then w z else 0) +
    OddCoverEdge23.total (OddCoverEdge23.cells (coord F)) (fun z => if p.2.2 = F.block z then w z else 0)) +
    4*(v+1))
  ring

lemma col_term (F : Frame) (b : Fin 2) (j : VertY) (u c : ℕ) (p : Cube) :
    (hingeTable F (mult c (OddCoverEdge23.cy (coord F) j))).atMark b u 0 p ≤
      c * OddCoverEdge23.colTerm (coord F) j b u p := by
  let w := OddCoverEdge23.cy (coord F) j
  have hr : (hingeTable F (mult c w)).row p.1 ≤
      c*OddCoverEdge23.colSlope (coord F) j p.1 := by
    unfold OddCoverEdge23.colSlope
    apply le_trans _ (scaled_sum _ _ _)
    simp only [hingeTable,onRow,mult,w,mul_ite,mul_zero,le_refl]
  have hj := extra F c w (b,p) 16 (u+1) (fun _ => Nat.sub_le _ _)
  simp only [HingeTable.atMark,Nat.zero_mul,Nat.add_zero,zero_add,mul_one]
  refine (Nat.add_le_add (Nat.add_le_add (inter F c w (b,p))
    (Nat.mul_le_mul_left u hr)) hj).trans_eq ?_
  unfold OddCoverEdge23.colTerm
  dsimp only [w]
  ring

lemma row_layer (F : Frame) (q : Quad) (i : Row) (v : ℕ) :
    hingeLayer F (fun _ => rate) q 0 (v+1) (i,0,0) ≤
      OddCoverEdge23.rowCost (coord F) q i (v+1) := by
  have hw : weightAt F.b (fun _ => rate) (reprX 0) (reprY (v+1)) (i,0,0) =
      mult (4*rate) (OddCoverEdge23.rx i) := by
    funext z
    change OddCoverEdge23.rx i z * 4 * rate = 4 * rate * OddCoverEdge23.rx i z
    ring
  simp only [hingeLayer,hw]
  have h := row_dom (row_term F q.1 i (v+1) (4*rate)) v q.2
  have hd : coarseDen 0 (v+1) = (v+2)*((v+2)*(6*5^(v+2))) := by
    simp [coarseDen,denX,denY]
  rw [hd]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

lemma col_layer (F : Frame) (q : Quad) (j : VertY) (u : ℕ) :
    hingeLayer F (fun _ => rate) q (u+1) 0 (0,j) ≤
      OddCoverEdge23.colCost (coord F) q j (u+1) := by
  let d := if u = 0 then 2 else 1
  let a := 2*rate
  let m := (u+2)*(3^(u+2)*20)
  have hw : weightAt F.b (fun _ => rate) (reprX (u+1)) (reprY 0) (0,j) =
      mult (d*a) (OddCoverEdge23.cy (coord F) j) := by
    funext z
    have hh : topX (rowUnit (0,j) z) (reprX (u+1)) = d*2 := by
      cases u <;> simp [reprX,topX,d]
    unfold weightAt
    rw [hh]
    change d * 2 * OddCoverEdge23.cy (coord F) j z * rate =
      d*(2*rate)*OddCoverEdge23.cy (coord F) j z
    ring
  have hd : coarseDen (u+1) 0 = d*m := by
    have hd' : denX (u+1) = d*3^(u+2) := by cases u <;> simp [d,denX]
    rw [coarseDen,hd',denY]
    unfold m
    ring
  have hm : 0 < m := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
  simp only [hingeLayer,hw,hd]
  refine up_bound _ _ _ (Nat.mul_pos (by unfold d;split <;> decide) hm) ?_
  apply (col_dom (col_term F q.1 j (u+1) (d*a)) u q.2).trans
  rw [Nat.mul_assoc d a,Nat.mul_assoc d m]
  exact Nat.mul_le_mul_left d (up_le _ _ hm)

lemma acc_bound (n : ℕ) {f h : ℕ → ℕ} (e : ∀ i, f i ≤ h i) :
    sumN f n ≤ OddCoverEdge23.acc h n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (e n)

theorem rows (g : ℕ) (i : Row) : (pieces g).rows i ≤ OddCoverEdge23.rows g i := by
  let t := hingeLayer (frame g) (fun _ => rate) (mark g)
  change 0 + sumN (fun v => t 0 (v+1) (i,0,0)) 8 ≤ _
  rw [Nat.zero_add]
  exact acc_bound 8 (f:=fun v => t 0 (v+1) (i,0,0))
    (h:=fun v => OddCoverEdge23.rowCost (coord (frame g)) (mark g) i (v+1))
    (fun v => row_layer (frame g) (mark g) i v)

theorem cols (g : ℕ) (j : VertY) : (pieces g).cols j ≤ OddCoverEdge23.cols g j := by
  let t := hingeLayer (frame g) (fun _ => rate) (mark g)
  exact acc_bound 11 (f:=fun u => t (1+u) 0 (0,j))
    (h:=fun u => OddCoverEdge23.colCost (coord (frame g)) (mark g) j (1+u))
    (fun u => by dsimp only; rw [Nat.add_comm 1 u]; exact col_layer (frame g) (mark g) j u)

theorem groups_eq : OddCoverPacked.groups17 = OddCoverEdge23.groups17 := by
  have h (n : ℕ) : OddCoverPacked.members n = OddCoverEdge23.members n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [OddCoverPacked.members,OddCoverEdge23.members,ih]
      rfl
  exact h _

end
end OddCoverEdgeBound23
#print axioms OddCoverEdgeBound23.rows
#print axioms OddCoverEdgeBound23.cols
