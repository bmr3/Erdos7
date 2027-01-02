import Directional27
import Mathlib.Tactic.Ring
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverInteger Finset
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] frame16 OddCoverTail26.index coefficient

def choose (a : Bool) (x y : ℕ) := if a then x else y

def project (t : Sums) (q : Quad) (u v : ℕ) (a b c : Bool) :=
  (t.arm q.1 + choose a (t.row q.2.1) t.R * (u+1) +
    choose b (t.col q.2.2.1) t.D * (v+1) + choose c (t.block q.2.2.2) t.B * (v+1) +
    t.hit * ((u+1)*(v+1))) * C

def exactMark (t : Sums) (q : Quad) (u v : ℕ) :=
  (center t q + bias t u v) * C

theorem select_le {α : Type} {xs : List α} {x y : α} (f : α → ℕ)
    (a : Bool) (hx : x ∈ xs) (h : a = true → x = y) :
    f x ≤ choose a (f y) (topOn xs f) := by
  unfold choose
  split
  · next ha => rw [h ha]
  · exact topOn_ok hx _

theorem projection_le {g : ℕ} (W : vec)
    (P : OddCoverInteger.Price) (hw : ∀ z ∈ (frame16 (g/560)).active, ∀ n,
      P z n = W z * (C*(n-1))) (q : Quad) (u v : ℕ) (a b c : Bool) :
    (allowedPlaces q a b c).sup (candidate (frame16 (g/560)) P q.1 u v) ≤
      project (collect g W) q u v a b c := by
  apply Finset.sup_le
  intro s hs
  obtain ⟨ha,hb,hc⟩ := (Finset.mem_filter.mp hs).2
  refine (detail_bound W P hw q.1 u v s).trans ?_
  unfold exactUpper project
  let t := collect g W
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_) ?_
  · exact Nat.mul_le_mul_right _ (select_le t.row a (List.mem_finRange _) ha)
  · exact Nat.mul_le_mul_right _ (select_le t.col b (List.mem_finRange _) hb)
  · exact Nat.mul_le_mul_right _ (select_le t.block c (List.mem_finRange _) hc)

theorem weight_projection (t : Sums) (q : Quad) (u v : ℕ) :
    (joinN u fun a => joinN v fun b => joinN v fun c => project t q u v a b c) =
      (u+1)*((v+1)*((v+1)*exactMark t q u v)) := by
  simp only [joinN,project,choose,exactMark,center,bias,if_true,Bool.false_eq_true,if_false]
  ring

theorem join_mono (n : ℕ) {f h : Bool → ℕ} (hb : ∀ b, f b ≤ h b) : joinN n f ≤ joinN n h :=
  Nat.add_le_add (hb _) (Nat.mul_le_mul_left _ (hb _))

theorem upper_div (a d b : ℕ) (hd : 0 < d) :
    OddCoverInteger.up a d ≤ b ↔ a ≤ d*b := by
  unfold OddCoverInteger.up
  rw [Nat.div_le_iff_le_mul hd,Nat.mul_comm b d];omega

theorem positive_den (u v : ℕ) : 0 < denX u * denY v := by
  apply Nat.mul_pos
  · rcases u with _|_|u
    · decide
    · decide
    · exact Nat.pow_pos (by decide : 0 < 3)
  · cases v with
    | zero => decide
    | succ v => exact Nat.pow_pos (by decide : 0 < 5)

theorem mark_layer {g : ℕ} (W : vec) (P : Table) (q : Quad) (u v : ℕ)
    (hw : ∀ z ∈ (frame16 (g/560)).active, ∀ n, P u v z n = W z * (C*(n-1))) :
    commonAt g P q u v ≤
      OddCoverInteger.up (exactMark (collect g W) q u v) (denX u*denY v) := by
  have h := positive_den u v
  have hd : 0 < coarseDen u v :=
    Nat.mul_pos (Nat.succ_pos u) (Nat.mul_pos (Nat.succ_pos v) (Nat.mul_pos (Nat.succ_pos v) h))
  have he : exactMark (collect g W) q u v ≤ (denX u*denY v) *
      OddCoverInteger.up (exactMark (collect g W) q u v) (denX u*denY v) :=
    (upper_div _ _ _ h).mp le_rfl
  rw [commonAt,upper_div _ _ _ hd]
  have ht : coarse (frame16 (g/560)) (P u v) q u v ≤
      (joinN u fun a => joinN v fun b => joinN v fun c => project (collect g W) q u v a b c) :=
    join_mono _ fun a => join_mono _ fun b => join_mono _ fun c =>
      projection_le W _ hw q u v a b c
  rw [weight_projection] at ht
  refine ht.trans ?_
  rw [coarseDen,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))

end
end Later27
#print axioms Later27.mark_layer
