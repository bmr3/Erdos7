import GroupBase24

/-! Exact scalar semantics of the per-layer maximum and the rounding
used in columns24.py. S can be any finite list of allowed marks read as
a set. An empty set gives maximum 0. -/
namespace OddCoverEnvelope23
open Finset OddCoverShape OddCoverGroups OddCoverInteger OddCoverBatch21
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
attribute [local irreducible] price frame16

theorem key32_formula (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (z : Grid)
    (hz : z ∈ (frame16 (g/560)).active) :
    key32 (describe g p b s z) =
    8 * (OddCoverRows18.mass g z.1 z.2 / 35 - 1) +
    4 * (if s.1 = z.1 then 1 else 0) +
    (if b = branch z.1 then 1 else 0) +
    (if s.2.1 = z.2 then 1 else 0) + (if s.2.2 = (frame16 (g/560)).block z then 1 else 0) := by
  have he : OddCoverRows18.mass g z.1 z.2 =
      154 - OddCoverPacked.cut18 g (frame16 (g/560)) z := by
    simp only [Frame.active,cells,mem_filter] at hz
    exact if_pos hz.2
  let k := if g%2 = 0 then 0 else (decodeQ16 (g/2%280)).score (frame16 (g/560)) z
  have hk : k ≤ 4 := by
    unfold k
    split
    · decide
    · exact Quad.score_le ..
  have hm : (massId (OddCoverRows18.mass g z.1 z.2)).val =
      OddCoverRows18.mass g z.1 z.2 / 35 - 1 := by
    rw [he]
    exact (show ∀ j : Fin 5, (massId (154-(42*j.val-49))).val =
      (154-(42*j.val-49))/35 - 1 by decide +kernel) ⟨k, by omega⟩
  simp only [key32,describe,hit,hm,apply_ite Fin.val,Fin.val_one,Fin.val_zero,Nat.add_assoc]

def unscaled24 (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (u i : ℕ) :=
  dot24 g p b s u i + (retained g p b s u).toFinset.sup
    (fun t => OddCoverEnvelope23.gain (plane u) t (index u) i)

theorem max32 (g : ℕ) (p : Places) (b : Fin 2) (S : Finset Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) :
    S.sup (fun s => candidate (frame16 (g/560)) (packedPrice g p u i) b u 0 s) =
    common u * S.sup (fun s => unscaled24 g p b s u i) := by
  have h (x : ℕ) :
      S.sup (fun s => candidate (frame16 (g/560)) (packedPrice g p u i) b u 0 s) ≤ x ↔
      common u * S.sup (fun s => unscaled24 g p b s u i) ≤ x := by
    rw [Nat.mul_comm (common u), ← Nat.le_div_iff_mul_le (common_pos u)]
    simp only [Finset.sup_le_iff]
    apply forall_congr'
    intro s
    apply forall_congr'
    intro _
    rw [candidate32 g p b s hu hi, Nat.le_div_iff_mul_le (common_pos u),Nat.mul_comm]
    rfl
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

def roundRaw24 (u a : ℕ) :=
  let d := if u = 0 then 120 else if u = 1 then 360 else 20 * 3^(u+1)
  (a + d - 1) / d

def roundPacked24 (u a : ℕ) :=
  let d := if u = 0 then 120 else 20 * 3^(u+1)
  ((if u = 0 then a else 2*a) + d - 1) / d

theorem round_equiv24 (u a : ℕ) :
    roundRaw24 u (common u * a) = roundPacked24 u a := by
  rcases u with _|_|u
  · simp [roundRaw24,roundPacked24,common]
  · change (4*a+360-1)/360 = (2*a+180-1)/180
    omega
  · rfl

theorem layer32 (g : ℕ) (p : Places) (b : Fin 2) (S : Finset Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) :
    roundRaw24 u (S.sup (fun s =>
      candidate (frame16 (g/560)) (packedPrice g p u i) b u 0 s)) =
    roundPacked24 u (S.sup (fun s => unscaled24 g p b s u i)) := by
  rw [max32 g p b S hu hi,round_equiv24]

theorem twelve32 (g : ℕ) (p : Places) (b : Fin 2) (S : ℕ → Finset Places)
    {i : ℕ} (hi : i < 39) :
    (∑ u ∈ range 12, roundRaw24 u ((S u).sup (fun s =>
      candidate (frame16 (g/560)) (packedPrice g p u i) b u 0 s))) =
    ∑ u ∈ range 12, roundPacked24 u ((S u).sup (fun s => unscaled24 g p b s u i)) := by
  exact Finset.sum_congr rfl fun _ hu => layer32 g p b _ (mem_range.mp hu) hi

end
end OddCoverEnvelope23
#print axioms OddCoverEnvelope23.key32_formula
#print axioms OddCoverEnvelope23.max32
#print axioms OddCoverEnvelope23.layer32
#print axioms OddCoverEnvelope23.twelve32
