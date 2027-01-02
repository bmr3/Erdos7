import EnvelopeBridge23
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
For a fixed mark, all 32 linear features can be shared by every price
lane. Only the jump uses the pruned set. Only the corner needs a new
weight table. Column levels 1 through 11 use the same 32 coefficients.
-/

namespace OddCoverEnvelope23
open Finset OddCoverShape OddCoverAxes OddCoverGroups OddCoverInteger OddCoverBatch21
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
attribute [local irreducible] price frame16

def key32 (d : Descriptor) : ℕ :=
  8*d.a.val + 4*d.f.val + d.b.val + d.k.val

lemma key32_lt (d : Descriptor) : key32 d < 32 := by
  unfold key32
  omega

def mass32 (t : ℕ) :=
  match t/8 with
  | 0 => 35 | 1 => 77 | 2 => 119 | _ => 154

def load32 (t u : ℕ) :=
  1 + t%4 + (t/4%2)*(u+1)

lemma key32_read (d : Descriptor) :
    mass32 (key32 d) = actualMass d.a ∧
    key32 d % 4 = d.b.val + d.k.val ∧ key32 d / 4 % 2 = d.f.val := by
  obtain ⟨a,b,f,k,x,y⟩ := d
  revert a b f k x y
  decide +kernel

lemma load32_read (d : Descriptor) (u : ℕ) :
    load32 (key32 d) u = 1+d.b.val+d.f.val*(u+1)+d.k.val := by
  rw [load32,(key32_read d).2.1,(key32_read d).2.2]
  omega

/-- This is the active-cell calculation in EnvelopeBridge23. It is
repeated here since the original lemma is private to that module. -/
private lemma active_mass {g : ℕ} {z : Grid} (hz : z ∈ (frame16 (g/560)).active) :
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

def baseLane24 (u i t : ℕ) :=
  slot (price (mass32 t) (load32 t u)) i

def coef24 (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (c : Bool) (t : ℕ) :=
  ∑ z ∈ (frame16 (g/560)).active with key32 (describe g p b s z) = t,
    actualWeight c (describe g p b s z).x (describe g p b s z).y

def dot24 (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (u i : ℕ) :=
  ∑ t ∈ range 32, coef24 g p b s (plane u) t * baseLane24 u i t

private lemma sum_times24 {α : Type*} (S : Finset α) (f : α → ℕ) (d : ℕ) :
    (∑ z ∈ S, f z) * d = ∑ z ∈ S, f z * d := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih => rw [sum_insert hz,sum_insert hz,Nat.add_mul,ih]

private lemma times_sum24 {α : Type*} (S : Finset α) (f : α → ℕ) (d : ℕ) :
    d * (∑ z ∈ S, f z) = ∑ z ∈ S, d * f z := by
  rw [Nat.mul_comm, sum_times24]
  exact sum_congr rfl fun _ _ => Nat.mul_comm _ _

/-- Any linear statistic on the 32 types. No occurrence is discarded. -/
theorem coef24_linear (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (c : Bool)
    (f : ℕ → ℕ) :
    (∑ t ∈ range 32, coef24 g p b s c t * f t) =
    ∑ z ∈ (frame16 (g/560)).active,
       actualWeight c (describe g p b s z).x (describe g p b s z).y *
       f (key32 (describe g p b s z)) := by
  have ht : ∀ z ∈ (frame16 (g/560)).active, key32 (describe g p b s z) ∈ range 32 :=
    fun z _ => mem_range.mpr (key32_lt _)
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun t _ => ?_
  rw [coef24,sum_times24]
  refine sum_congr rfl fun z hz => ?_
  rw [(mem_filter.mp hz).2]

theorem value32 (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (u i : ℕ) :
    value (frame16 (g/560)) (packedPrice g p u i) (base (frame16 (g/560)) b u 0 s) =
    common u * dot24 g p b s u i := by
  unfold value dot24
  rw [coef24_linear,times_sum24]
  refine sum_congr rfl fun z hz => ?_
  have hm : actualMass (describe g p b s z).a = OddCoverRows18.mass g z.1 z.2 :=
    active_mass hz
  simp only [packedPrice,baseLane24,factor_eq g p b s z u,load_eq g p b s z u,
    load32_read,(key32_read (describe g p b s z)).1,hm,Nat.mul_assoc]

def compressed24 (g : ℕ) (p : Places) (b : Fin 2) (s : Places) (u i : ℕ) :=
  common u * (dot24 g p b s u i + (retained g p b s u).toFinset.sup
    (fun t => OddCoverEnvelope23.gain (plane u) t (index u) i))

theorem candidate32 (g : ℕ) (p : Places) (b : Fin 2) (s : Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) :
    candidate (frame16 (g/560)) (packedPrice g p u i) b u 0 s =
    compressed24 g p b s u i := by
  rw [packed_candidate g p b s hu hi,value32,compressed24,Nat.mul_add]
  rfl

theorem scaled32 (g : ℕ) (p : Places) (b : Fin 2) (s : Places)
    {u i : ℕ} (hu : u < 12) (hi : i < 39) (P : Price) (C : ℕ → OddCoverRows18.Curve)
    (hs : ∀ r j, OddCoverRows18.cell (frame16 (g/560)) P (r,j) =
      fun n => OddCoverRows18.factor (frame16 (g/560)) p u 0 (r,j) *
        C (OddCoverRows18.mass g r j) n)
    (hp : ∀ a ∈ OddCoverRows18.choices, ∀ n ≤ 140, slot (price a n) i = C a n) :
    candidate (frame16 (g/560)) P b u 0 s = compressed24 g p b s u i := by
  rw [candidate_of_scaled g p b s hu hi P C hs hp,value32,compressed24,Nat.mul_add]
  rfl

end
end OddCoverEnvelope23
#print axioms OddCoverEnvelope23.coef24_linear
#print axioms OddCoverEnvelope23.value32
#print axioms OddCoverEnvelope23.candidate32
#print axioms OddCoverEnvelope23.scaled32
