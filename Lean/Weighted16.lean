import Layer16
import Choices16
/-! Scaling the two layer bounds and rounding up once per layer.
All operations in the upper bound itself are natural-number operations. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
variable {F : Frame} {p : RealPrice} {P : Price} {D : ℕ}

def scale (P : Price) (w : Grid → ℕ) : Price := fun z n => w z * P z n

lemma Major.scale_le (h : Major F p P D) (d : ℕ) (w : Grid → ℕ) (v : Grid → ℝ)
    (hd : 0 < d) (he : ∀ z, d * v z = w z) :
    Major F (fun z x => v z * p z x) (scale P w) (d*D) := by
  constructor
  · intro z hz n
    simp only [scale,Nat.cast_mul]
    rw [mul_mul_mul_comm,he]
    exact mul_le_mul_of_nonneg_left (h.level z hz n) (Nat.cast_nonneg _)
  · intro z hz n t
    have hn : 0 ≤ v z := by
      apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
      rw [he]
      exact Nat.cast_nonneg _
    simp only [← mul_sub (v z),← mul_add (v z)]
    exact mul_le_mul_of_nonneg_left (h.together z hz n t) hn

def weighted (S : Site F) (s : ℕ) (k : Fin 140) (P : Price) (u v : ℕ) :=
  scale P (fun z => numX (x6 S s z (vertexCode.symm k).1) u *
    numY (y20 S s z (vertexCode.symm k).2) v)

lemma Major.weighted_le (h : Major F p P D) (S : Site F) (s : ℕ) (k : Fin 140) (u v : ℕ) :
    Major F (S.shortPrice s k p u v) (weighted S s k P u v) (denX u * denY v * D) := by
  refine h.scale_le (denX u * denY v) _ (fun z =>
    layer 3 (S.vx s z (vertexCode.symm k).1) u *
    layer 5 (S.vy s z (vertexCode.symm k).2) v) (Nat.mul_pos (denX_pos _) (denY_pos _)) ?_
  intro z
  dsimp only
  rw [x6_eq,y20_eq,Nat.cast_mul,mul_mul_mul_comm,layer_x _ _ (x6_le ..),
    layer_y _ _ (y20_le ..),Nat.cast_mul]

def up (n d : ℕ) : ℕ := (n+d-1)/d

lemma up_le (n d : ℕ) (hd : 0 < d) : n ≤ d * up n d := by
  have h := Nat.div_add_mod (n+d-1) d
  have he := Nat.mod_lt (n+d-1) hd
  unfold up
  omega

lemma round_layer {x : ℝ} {n d : ℕ} (hd : 0 < d)
    (h : ((d*D:ℕ):ℝ) * x ≤ n) : D*x ≤ (up n d : ℝ) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hd)
  rw [← mul_assoc,← Nat.cast_mul]
  exact h.trans (by exact_mod_cast up_le n d hd)

def coarseDen (u v : ℕ) := (u+1)*((v+1)*((v+1)*(denX u * denY v)))

def first (S : Site F) (s : ℕ) (k : Fin 140) (P : Price) (q : Quad) (u v : ℕ) :=
  up (coarse F (weighted S s k P u v) q u v) (coarseDen u v)

def second (S : Site F) (s : ℕ) (k : Fin 140) (P : Price) (q : Quad) (u v : ℕ) (y : Grid) :=
  up (refined F (weighted S s k P u v) q u v y) (denX u * denY v)

lemma Major.first_le (h : Major F p P D) (S : Site F) (s : ℕ) (k : Fin 140)
    (q : Quad) (u v : ℕ) :
    D * F.coarse (S.shortPrice s k p u v) q u v ≤ (first S s k P q u v : ℝ) := by
  have hx := denX_pos u
  have hy := denY_pos v
  refine round_layer (d:=coarseDen u v) (by unfold coarseDen;positivity) ?_
  simpa only [coarseDen,Nat.mul_assoc] using (h.weighted_le S s k u v).coarse_le q u v

lemma Major.second_le (h : Major F p P D) (S : Site F) (s : ℕ) (k : Fin 140)
    (q : Quad) (u v : ℕ) (y : Grid) (hy : y ∈ F.active) :
    D * F.refined (S.shortPrice s k p u v) q u v y ≤ (second S s k P q u v y : ℝ) :=
  round_layer (Nat.mul_pos (denX_pos u) (denY_pos v)) ((h.weighted_le S s k u v).refined_le q u v y hy)

end
end OddCoverInteger
#print axioms OddCoverInteger.Major.first_le
#print axioms OddCoverInteger.Major.second_le
