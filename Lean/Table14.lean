import Match14

/-!
# Conditional table entries give the exact reserve on the original window

The only matching conditions are the shape, the leading vertex and the
two optional cell indices. No equality of area, further assumption on the
table of depths or restriction on the exponents is needed.
-/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {F : Frame} {e : Entry} {row : ℕ} {S : Site F} {s : ℕ}

private def coef (F : Frame) (e : Entry) (z : Grid) (i : Fin 3) : ℝ :=
  if z ∈ F.active then (e.w (F.idx z) i.val:ℝ) / 1000 else 0

private lemma coef_sum (F : Frame) (e : Entry) (z : Grid) (hz : z ∈ F.active) :
    ∑ i, coef F e z i = (e.weight (F.idx z):ℝ)/1000 := by
  simp [coef,hz,Entry.weight,Fin.sum_univ_succ]
  ring

def tableRule (h : S.Matches s e) (hv : Valid e row) (X Y : Grid → Fin 5) : Rule where
  w := coef F e
  x := X
  y := Y
  nn z i := by unfold coef; split <;> positivity
  le z := by
    by_cases hz : z ∈ F.active
    · rw [coef_sum _ _ _ hz,div_le_one (by norm_num : (0:ℝ) < 1000)]
      have he : F.idx z < size e.shape := h.1.symm ▸ (F.idx_spec z hz).1
      exact_mod_cast (show e.weight (F.idx z) ≤ 1000 from hv.1 _ he)
    · simp [coef,hz]

lemma tableRule_mass (h : S.Matches s e) (hv : Valid e row) (X Y : Grid → Fin 5)
    (z : Grid) (hz : z ∈ F.active) :
    (tableRule h hv X Y).mass z = (e.weight (F.idx z):ℝ)/1000 :=
  coef_sum F e z hz

private lemma x_bounded (e : Entry) (v k : ℕ) : x e v k ≤ 6 := by
  have h (b : Bool) : (if b then (2:ℕ) else 0) ≤ 2 := by cases b <;> decide
  have k (b : Bool) : (if b then (1:ℕ) else 0) ≤ 2 := by cases b <;> decide
  exact Nat.add_le_add (Nat.add_le_add (h _) (k _)) (h _)

private lemma y_bounded (e : Entry) (v k : ℕ) : y e v k ≤ 20 := by
  have h (b : Bool) : (if b then (4:ℕ) else 0) ≤ 4 := by cases b <;> decide
  have k (b : Bool) : (if b then (1:ℕ) else 0) ≤ 4 := by cases b <;> decide
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h _) (h _)) (k _)) (k _)) (h _)

private lemma mass_sum (e : Entry) (v n : ℕ) :
    mass e v n = ∑ k ∈ range n, (6-x e v k)*(20-y e v k)*e.weight k := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [mass,ih,sum_range_succ]

lemma Site.mass_match (h : S.Matches s e) (hv : Valid e row)
    (X Y : Grid → Fin 5) (i : Row) (j : VertY) :
    (mass e (vertexCode (i,j)).val (size e.shape):ℝ) =
      120000 * ∑ z ∈ F.active,
        (1-S.vx s z i)*(1-S.vy s z j)*(tableRule h hv X Y).mass z := by
  rw [mass_sum,h.1,← F.idx_sum,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (x_bounded _ _ _),
    Nat.cast_sub (y_bounded _ _ _), Site.x_match h i j z hz, Site.y_match h i j z hz,
    tableRule_mass _ _ _ _ _ hz]
  push_cast
  ring

theorem Site.funds_match (h : S.Matches s e) (hv : Valid e row)
    (X Y : Grid → Fin 5) (i : Row) (j : VertY) :
    S.funds s (tableRule h hv X Y) i j = supportMass row (vertexCode (i,j)) := by
  have hh := Site.mass_match h hv X Y i j
  rw [hv.2 _,Site.penalty_match h,Nat.cast_add,Nat.cast_mul] at hh
  norm_num at hh
  unfold Site.funds supportMass
  linarith only [hh]

variable {n a b : ℕ} {d t : Table n}

theorem Region.reserve_table (R : Region F d t a b) (h : R.toSite.Matches s e)
    (hv : Valid e row) (X Y : Grid → Fin 5) :
    reserve a b s (window a b s d t F) (R.mix s (tableRule h hv X Y)) =
      ∑ k, R.coeff k * supportMass row k := by
  rw [R.reserve_eq,R.weighted]
  simp_rw [Site.funds_match h hv X Y]

end
end OddCoverShape
#print axioms OddCoverShape.Region.reserve_table
