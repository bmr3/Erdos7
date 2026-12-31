import TriplePrice23

/-! Finite arithmetic for the bounded witnesses in note/Triple23.md.
The expectation argument and the reduction to the finite comparisons
are given in writing. All nine error terms are rounded upwards. -/
namespace OddCoverTriple23
set_option maxRecDepth 10000

def outer : List Nat := (List.range 7).map p
def heightScale : Nat := 10^15

theorem tail_constants :
    4096 * mulList (outer.map (fun q => q+4)) =
      38709 * mulList (outer.map (fun q => q-1)) ∧
    407 * 8 * 15^2 = 1800 * (15 * 15^2 + 64 * (2*15 + 3 + 5)) - 1800 * 3 * 8 * 15^2 :=
  by decide +kernel

-- The left tail is (15/8)(D-1) (3^(-a) + 5^(-b)).
-- Each outer coordinate costs H(3) * D * 5 / ((p+4)*p^k).
def loss (a b : Nat) (ks : List Nat) :=
  let first := fun (z : Nat) => up (heightScale*15*(38709-4096)) (8*4096*z)
  let term := fun (q k : Nat) =>
    up (heightScale*407*38709*5) (1800*4096*(q+4)*q^k)
  first (3^a) + first (5^b) + (List.zipWith term outer ks).sum

def heightOK (a b : Nat) (ks : List Nat) (ppm : Nat) : Bool :=
  let u := total ((List.range 9).map proposal)
  ks.length == 7 && ks.all (fun k => 1 ≤ k) &&
  (4*u.a < 3*capScale) && (2*u.b < capScale) &&
  1000000*(u.c*heightScale + 1250*loss a b ks*capScale) + ppm*capScale*heightScale <
    250000*capScale*heightScale

theorem bounded_costs :
    heightOK 20 13 [10,8,7,7,6,6,6] 15000 = true ∧
    heightOK 16 11 [8,6,6,5,5,4,4] 10000 = true ∧
    heightOK 16 10 [7,6,5,5,4,4,4] 1000 = true := by decide +kernel

#print axioms tail_constants
#print axioms bounded_costs
end OddCoverTriple23
