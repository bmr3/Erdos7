import EnvelopeGrid23
import Curves18

/-! Geometric input to the local increment reduction. The 39 price planes
are those of PriceData21. The common factor at u=1 is 4, while it is 2
for u=2,...,11. At u=0 the horizontal weights vary by cell. -/
namespace OddCoverEnvelope23
open Finset OddCoverShape OddCoverAxes OddCoverGroups OddCoverInteger OddCoverBatch21
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
attribute [local irreducible] price frame16

def massId (a : ℕ) : Fin 4 :=
  if a = 35 then 0 else if a = 77 then 1 else if a = 119 then 2 else 3

private lemma massId_ok {g : ℕ} {z : Grid} (hz : z ∈ (frame16 (g/560)).active) :
    actualMass (massId (OddCoverRows18.mass g z.1 z.2)) = OddCoverRows18.mass g z.1 z.2 := by
  have he : OddCoverRows18.mass g z.1 z.2 =
      154 - OddCoverPacked.cut18 g (frame16 (g/560)) z := by
    simp only [Frame.active,cells,mem_filter] at hz
    exact if_pos hz.2
  rw [he]
  let k := if g%2 = 0 then 0 else (decodeQ16 (g/2%280)).score (frame16 (g/560)) z
  have hk : k ≤ 4 := by
    unfold k
    split
    · decide
    · exact Quad.score_le ..
  change actualMass (massId (154-(42*k-49))) = 154-(42*k-49)
  have hh : ∀ j : Fin 5, actualMass (massId (154-(42*j.val-49))) = 154-(42*j.val-49) :=
    by decide +kernel
  exact hh ⟨k,by omega⟩

def hit (F : Frame) (s : Places) (z : Grid) : Fin 3 :=
  ⟨(if s.2.1 = z.2 then 1 else 0) + (if s.2.2 = F.block z then 1 else 0),
   by split_ifs <;> decide⟩

def describe (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (z : Grid) : Descriptor :=
  let F := frame16 (g/560)
  { a := massId (OddCoverRows18.mass g z.1 z.2)
    b := if b = branch z.1 then 1 else 0
    f := if s.1 = z.1 then 1 else 0
    k := hit F s z
    x := if p.1 = z.1 then 1 else 0
    y := hit F p z }

def common : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | _+2 => 2

lemma common_pos (u : ℕ) : 0 < common u := by
  rcases u with _|_|u <;> simp [common]

def plane (u : ℕ) := u == 0
def index (u : ℕ) := u - 1

lemma index_ok {u : ℕ} (hu : u < 12) : index u < levels (plane u) := by
  simp only [levels,plane,index,beq_iff_eq]
  split <;> omega

lemma extra_eq (u : ℕ) : extra (plane u) (index u) = u + 1 := by
  simp only [extra,plane,index,beq_iff_eq]
  split <;> omega

lemma factor_eq (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (z : Grid) (u : ℕ) :
    let d := describe g p b s z
    OddCoverRows18.factor (frame16 (g/560)) p u 0 z =
      common u * actualWeight (plane u) d.x d.y := by
  let F := frame16 (g/560)
  have hy : colUnit F.b p z = 5 * (hit F p z).val := by
    simp only [colUnit,hit,Frame.block]
    split_ifs <;> decide
  simp only [describe,OddCoverRows18.factor,actualWeight,topY]
  change topX (rowUnit p z) u * (16 - colUnit F.b p z) = _
  rw [hy]
  rcases u with _|_|u <;> by_cases h : p.1 = z.1 <;>
    simp [rowUnit,h,plane,common,topX,F]

lemma load_eq (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (z : Grid) (u : ℕ) :
    let d := describe g p b s z
    base (frame16 (g/560)) b u 0 s z = 1+d.b.val+d.f.val*(u+1)+d.k.val := by
  simp only [describe,base,hit,apply_ite Fin.val,Fin.val_one,Fin.val_zero,
    ite_mul,one_mul,zero_mul,Nat.add_assoc]

def active (g : ℕ) :=
  ((List.finRange 5).flatMap fun r => (List.finRange 4).map fun j => (r,j)).filter
    fun z => decide (z ∈ (frame16 (g/560)).active)

lemma mem_active (z : Grid) (g : ℕ) : z ∈ active g ↔ z ∈ (frame16 (g/560)).active := by
  simp [active]

def descriptors (g : ℕ) (p : Places) (b : Fin 2) (s : Places) :=
  (active g).map (describe g p b s)

def retained (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (u : ℕ) :=
  reduce (plane u) ((descriptors g p b s).map (code (plane u)))

def packedPrice (g : ℕ) (p : Places) (u i : ℕ) : Price :=
  fun z n => OddCoverRows18.factor (frame16 (g/560)) p u 0 z *
    slot (price (OddCoverRows18.mass g z.1 z.2) n) i

theorem jump_eq (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (u i : ℕ)
    (z : Grid) (hz : z ∈ (frame16 (g/560)).active) :
    jump (packedPrice g p u i) (base (frame16 (g/560)) b u 0 s) ((u+1)*(0+1)) z =
      common u * localGain (plane u) (describe g p b s z) (index u) i := by
  have hm : actualMass (describe g p b s z).a = OddCoverRows18.mass g z.1 z.2 :=
    massId_ok hz
  simp only [jump,packedPrice,localGain,extra_eq,hm,factor_eq g p b s z u,load_eq g p b s z u,
    Nat.zero_add,Nat.mul_one,Nat.mul_sub,Nat.mul_assoc]


def reducedJump (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (u i : ℕ) :=
  common u * (retained g p b s u).toFinset.sup
    (fun t => OddCoverEnvelope23.gain (plane u) t (index u) i)

theorem gain_formula (g : ℕ) (p : Places) (b : Fin 2) (s : Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) :
    OddCoverInteger.gain (frame16 (g/560)) (packedPrice g p u i)
      (base (frame16 (g/560)) b u 0 s) ((u+1)*(0+1)) =
      reducedJump g p b s u i := by
  have aux (cap : ℕ) :
      OddCoverInteger.gain (frame16 (g/560)) (packedPrice g p u i)
        (base (frame16 (g/560)) b u 0 s) ((u+1)*(0+1)) ≤ cap ↔
        reducedJump g p b s u i ≤ cap := by
    unfold OddCoverInteger.gain reducedJump retained
    rw [Nat.mul_comm (common u), ← Nat.le_div_iff_mul_le (common_pos u)]
    simp only [Finset.sup_le_iff,List.mem_toFinset]
    rw [← grid_iff (index_ok hu) hi]
    constructor
    · intro h d hd
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
      have ha := (mem_active z g).mp hz
      rw [Nat.le_div_iff_mul_le (common_pos u), Nat.mul_comm,
        ← jump_eq g p b s u i z ha]
      exact h z ha
    · intro h z hz
      rw [jump_eq g p b s u i z hz, Nat.mul_comm, ← Nat.le_div_iff_mul_le (common_pos u)]
      exact h _ (List.mem_map.mpr ⟨z,(mem_active z g).mpr hz,rfl⟩)
  exact le_antisymm ((aux _).mpr le_rfl) ((aux _).mp le_rfl)

theorem packed_candidate (g : ℕ) (p : Places) (b : Fin 2) (s : Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) :
    candidate (frame16 (g/560)) (packedPrice g p u i) b u 0 s =
      value (frame16 (g/560)) (packedPrice g p u i) (base (frame16 (g/560)) b u 0 s) +
      reducedJump g p b s u i := by
  simp only [candidate,gain_formula g p b s hu hi]

theorem candidate_of_prices (g : ℕ) (p : Places) (b : Fin 2) (s : Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) (P : Price)
    (hP : ∀ z ∈ (frame16 (g/560)).active, ∀ n ≤ 28, P z n = packedPrice g p u i z n) :
    candidate (frame16 (g/560)) P b u 0 s =
      value (frame16 (g/560)) (packedPrice g p u i) (base (frame16 (g/560)) b u 0 s) +
      reducedJump g p b s u i := by
  rw [← packed_candidate g p b s hu hi]
  let F := frame16 (g/560)
  let x := base F b u 0 s
  have hx (z : Grid) : x z + (u+1)*(0+1) ≤ 28 := by
    simp only [x,base,Nat.zero_add,Nat.mul_one]
    split_ifs <;> omega
  have e (z : Grid) (hz : z ∈ F.active) : P z (x z) = packedPrice g p u i z (x z) :=
    hP z hz _ ((Nat.le_add_right ..).trans (hx z))
  simp only [candidate,value,OddCoverInteger.gain]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl e) ?_
  apply Finset.sup_congr rfl
  intro z hz
  change jump P x _ z = jump _ x _ z
  unfold jump
  rw [e z hz, hP z hz _ (hx z)]

/-- These two hypotheses have the shapes of scaled_eq and price_eq. -/
theorem candidate_of_scaled (g : ℕ) (p : Places) (b : Fin 2) (s : Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) (P : Price) (C : ℕ → OddCoverRows18.Curve)
    (hs : ∀ r j, OddCoverRows18.cell (frame16 (g/560)) P (r,j) =
      fun n => OddCoverRows18.factor (frame16 (g/560)) p u 0 (r,j) *
        C (OddCoverRows18.mass g r j) n)
    (hp : ∀ a ∈ OddCoverRows18.choices, ∀ n ≤ 140, slot (price a n) i = C a n) :
    candidate (frame16 (g/560)) P b u 0 s =
      value (frame16 (g/560)) (packedPrice g p u i) (base (frame16 (g/560)) b u 0 s) +
      reducedJump g p b s u i := by
  apply candidate_of_prices g p b s hu hi P
  intro z hz n hn
  have h := congrFun (hs z.1 z.2) n
  have ha : OddCoverRows18.mass g z.1 z.2 ∈ OddCoverRows18.choices := by
    have hm : ∀ m : Fin 4, actualMass m ∈ OddCoverRows18.choices := by decide +kernel
    exact (massId_ok hz) ▸ hm (massId (OddCoverRows18.mass g z.1 z.2))
  simp only [packedPrice,hp _ ha n (by omega)]
  simpa only [OddCoverRows18.cell,if_pos hz] using h

end
end OddCoverEnvelope23
#print axioms OddCoverEnvelope23.gain_formula
#print axioms OddCoverEnvelope23.packed_candidate
#print axioms OddCoverEnvelope23.candidate_of_scaled
