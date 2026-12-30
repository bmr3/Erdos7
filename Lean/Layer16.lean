import Inc16
/-! Exact integer layer factors, including the exceptional second
ternary weight when the horizontal deletion exceeds two thirds. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {F : Frame}

def x6 (D : Site F) (s : ℕ) (z : Grid) (i : Row) : ℕ :=
  (if D.row = z.1 then 2 else 0) + (if 0 < s ∧ D.cutX = z then 2 else 0) +
  (if i = z.1 then 1 else 0)

def y20 (D : Site F) (s : ℕ) (z : Grid) (j : VertY) : ℕ :=
  (if D.col = z.2 then 4 else 0) + (if D.bl = F.block z then 4 else 0) +
  (if 1 < s ∧ D.cutY = z then 4 else 0) + (if j.1 = z.2 then 1 else 0) +
  (if j.2 = F.block z then 1 else 0)

lemma x6_eq (D : Site F) (s : ℕ) (z : Grid) (i : Row) :
    D.vx s z i = (x6 D s z i:ℝ)/6 := by
  simp [Site.vx,Site.horizontal,OddCoverClip.horizontal,x6,xInd]

lemma y20_eq (D : Site F) (s : ℕ) (z : Grid) (j : VertY) :
    D.vy s z j = (y20 D s z j:ℝ)/20 := by
  simp [Site.vy,Site.vertical,OddCoverClip.vertical,y20,cInd,bInd]

lemma x6_le (D : Site F) (s : ℕ) (z : Grid) (i : Row) : x6 D s z i ≤ 5 := by
  unfold x6
  split_ifs <;> decide

lemma y20_le (D : Site F) (s : ℕ) (z : Grid) (j : VertY) : y20 D s z j ≤ 14 := by
  unfold y20
  split_ifs <;> decide

def denX : ℕ → ℕ
  | 0 => 6
  | 1 => 18
  | n+2 => 3^(n+3)

def denY : ℕ → ℕ
  | 0 => 20
  | n+1 => 5^(n+2)

def numX (x : ℕ) : ℕ → ℕ
  | 0 => 4-x
  | 1 => 4-3*(x-4)
  | _+2 => 2

def numY (y : ℕ) : ℕ → ℕ
  | 0 => 16-y
  | _+1 => 4

lemma denX_pos (u : ℕ) : 0 < denX u := by
  rcases u with _|_|u <;> simp only [denX] <;> positivity
lemma denY_pos (v : ℕ) : 0 < denY v := by
  rcases v with _|v <;> simp only [denY] <;> positivity

lemma layer_x (x u : ℕ) (h : x ≤ 5) :
    denX u * layer 3 ((x:ℝ)/6) u = numX x u := by
  have hx : (x:ℝ) ≤ 5 := by exact_mod_cast h
  rw [ternary _ (by positivity) (by linarith)]
  rcases u with _|_|u
  · interval_cases x <;> norm_num [denX,numX,max_def]
  · interval_cases x <;> norm_num [denX,numX,max_def]
  · simp only [denX,numX,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
    rw [show u+3 = (u+2)+1 by rfl, pow_succ (3:ℝ)]
    field_simp
    ring

lemma layer_y (y v : ℕ) (h : y ≤ 14) :
    denY v * layer 5 ((y:ℝ)/20) v = numY y v := by
  have hy : (y:ℝ) ≤ 14 := by exact_mod_cast h
  rw [quinary _ (by positivity) (by linarith)]
  rcases v with _|v
  · simp only [denY,numY,Nat.cast_sub (show y ≤ 16 by omega),Nat.cast_ofNat]
    ring
  · simp only [denY,numY,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
    rw [show v+2 = (v+1)+1 by rfl,pow_succ (5:ℝ)]
    field_simp
    ring

end
end OddCoverInteger
#print axioms OddCoverInteger.layer_x
#print axioms OddCoverInteger.layer_y
