import Corner26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000
set_option Elab.async false

def load0 (b : Fin 2) (z : Grid) (q : Quad) :=
  1 + (if q.1 = branch z.1 then 1 else 0) + (if q.2.1 = z.1 then 1 else 0) +
    (if q.2.2.1 = z.2 then 1 else 0) + (if q.2.2.2 = blockNumber b (branch z.1,z.2) then 1 else 0)
def flag (u v : ℕ) := if u = v then 1 else 0
def valid (b : Fin 2) (z : Grid) (i : ℕ) :=
  let n := load0 b z (decodeQ16 i)
  let m := mask b z
  (digit m.a i == flag n 1) && (digit m.b i == flag n 2) &&
    (digit m.c i == flag n 3) && (digit m.d i == flag n 4) && (digit m.e i == flag n 5)

theorem all_valid : ∀ b : Fin 2, ∀ r : Fin 5, ∀ c : Fin 4,
    (List.range 280).all (valid b (r,c)) = true := by decide +kernel

theorem valid_mask (b : Fin 2) (z : Grid) (i : ℕ) (hi : i < 280) :
    valid b z i = true :=
  List.all_eq_true.mp (all_valid b z.1 z.2) i (List.mem_range.mpr hi)

end
end CommonCorner26
#print axioms CommonCorner26.valid_mask
