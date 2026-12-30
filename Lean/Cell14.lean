import Tensor14
import Power14
/-! Every increasing convex function of a weighted anchor load on an
actual cell can be estimated on the 140 interpolating vertices. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {n a b : ℕ} {F : Frame} {d t : Table n}

def Site.layerPair (D : Site F) (s : ℕ) (z : Grid) (a b : ℕ)
    (k : Fin 140) (u v : ℕ) :=
  clipped 3 (D.vx s z (vertexCode.symm k).1) (a+1) u *
    clipped 5 (D.vy s z (vertexCode.symm k).2) (b+1) v

theorem Region.pair_eq (R : Region F d t a b) (ha : 1 ≤ a)
    (s : ℕ) (z : Grid) (u v : ℕ) :
    cellArea a b * (clipped 3 (R.dx s z) (a+1) u * clipped 5 (R.dy s z) (b+1) v) =
    ∑ k, R.coeff k * R.layerPair s z a b k u v := by
  rw [R.weighted,R.interpolate_clipped s z _ _ _ _ (by omega) (by omega)]
  simp only [Site.layerPair,Equiv.symm_apply_apply]

def layerCharge (D : Site F) (s : ℕ) (z : Grid) (a b : ℕ) (g : ℕ → ℕ → ℝ) (k : Fin 140) :=
  ∑ u ∈ range (a+2), ∑ v ∈ range (b+2), D.layerPair s z a b k u v * g u v

theorem Region.charges (R : Region F d t a b) (ha : 1 ≤ a)
    (s : ℕ) (z : Grid) (g : ℕ → ℕ → ℝ) :
    cellArea a b * (∑ u ∈ range (a+2), ∑ v ∈ range (b+2),
      (clipped 3 (R.dx s z) (a+1) u * clipped 5 (R.dy s z) (b+1) v) * g u v) =
    ∑ k, R.coeff k * layerCharge R.toSite s z a b g k := by
  simp only [layerCharge,mul_sum,← mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, ← R.pair_eq ha,mul_assoc]
  ring

def layerLoad (d : Table n) (S : Finset (Fin n)) (w : Fin n → ℝ) (u v : ℕ) :=
  loadAt S w fun i => d i 0 - 2 ≤ u ∧ d i 1 - 1 ≤ v

def Region.cellCost (R : Region F d t a b) (s : ℕ) (z : Grid) (g : Point → ℝ) :=
  ∑ p ∈ X a s d t F z ×ˢ Y b s d t F z, R.weight s z * g p

theorem Region.cell_bound (R : Region F d t a b) (ha : 1 ≤ a)
    (s : ℕ) {z : Grid} (hz : z ∈ F.active)
    (S : Finset (Fin n)) (w : Fin n → ℝ)
    (hd : ∀ i ∈ S, d i 0 ≤ a+3) (he : ∀ i ∈ S, d i 1 ≤ b+2)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    R.cellCost s z (fun p => f (loadAt S w (Anchor d t p.1 p.2))) ≤
      ∑ k, R.coeff k * layerCharge R.toSite s z a b
        (fun u v => f (layerLoad d S w u v)) k := by
  rw [← R.charges ha]
  have h := tensor (R.tx s z hz) (R.ty s z hz) (R.dx_bounds _ _).1
    ((R.dx_bounds _ _).2.trans (by norm_num)) (R.dy_bounds _ _).1 S
    (fun i => d i 0) (fun i => d i 1) (fun i => t i 0) (fun i => t i 1) w hd he hw hf hmono
  refine le_trans ?_ h
  rw [Region.cellCost,sum_product,sum_comm,Region.weight,dif_pos hz]
  simp only [mul_sum,← mul_assoc]
  exact le_of_eq (sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_comm (R.tx s z hz).scale]; rfl)

end
end OddCoverShape
#print axioms OddCoverShape.Region.cell_bound
