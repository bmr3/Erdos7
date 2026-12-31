import EnvelopeKeep23

/-! A local active cell, in numerical form. b is the branch match, f the
row match, k the count of marked column and block matches, x the residual
row match, and y the number of residual column and block matches. -/
namespace OddCoverEnvelope23
open OddCoverBatch21
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

structure Descriptor where
  a : Fin 4
  b : Fin 2
  f : Fin 2
  k : Fin 3
  x : Fin 2
  y : Fin 3

def code (c : Bool) (d : Descriptor) :=
  let j := 8*d.a.val + 4*d.f.val + d.b.val + d.k.val
  (if c then 6 else 3)*j + (2-d.y.val) + (if c && d.x.val == 0 then 3 else 0)

def actualMass (a : Fin 4) : ℕ :=
  if a.val = 0 then 35 else if a.val = 1 then 77 else if a.val = 2 then 119 else 154

def actualWeight (c : Bool) (x : Fin 2) (y : Fin 3) :=
  (if c && x.val == 0 then 4 else 1) * (16 - 5*y.val)

theorem decoded (c : Bool) (d : Descriptor) :
    code c d < count c ∧ mass c (code c d) = actualMass d.a ∧
    weight c (code c d) = actualWeight c d.x d.y ∧
    typ c (code c d) % 4 = d.b.val + d.k.val ∧
    typ c (code c d) / 4 % 2 = d.f.val := by
  obtain ⟨a,b,f,k,x,y⟩ := d
  revert c a b f k x y
  decide +kernel

def localGain (c : Bool) (d : Descriptor) (j i : ℕ) :=
  let u := extra c j
  let n := 1 + d.b.val + d.f.val*u + d.k.val
  let a := actualMass d.a
  actualWeight c d.x d.y * (slot (price a (n+u)) i - slot (price a n) i)

theorem gain_eq (c : Bool) (d : Descriptor) (j i : ℕ) :
    gain c (code c d) j i = localGain c d j i := by
  obtain ⟨_,ha,hw,hk,hf⟩ := decoded c d
  have hn : load c (code c d) j = 1 + d.b.val + d.f.val * extra c j + d.k.val := by
    rw [load,hk,hf]
    omega
  simp only [localGain,gain,ha,hw,hn]

theorem grid_iff {c : Bool} {j i : ℕ} (hj : j < levels c) (hi : i < 39)
    (xs : List Descriptor) (cap : ℕ) :
    (∀ d ∈ xs, localGain c d j i ≤ cap) ↔
    (∀ t ∈ reduce c (xs.map (code c)), gain c t j i ≤ cap) := by
  have hv : ∀ t ∈ xs.map (code c), t < count c := by
    intro t ht
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp ht
    exact (decoded c d).1
  rw [← reduce_iff hj hi _ hv]
  constructor
  · intro h t ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    rw [gain_eq]
    exact h d hd
  · intro h d hd
    rw [← gain_eq]
    exact h _ (List.mem_map.mpr ⟨d,hd,rfl⟩)

end OddCoverEnvelope23
#print axioms OddCoverEnvelope23.grid_iff
