import LocalWindow25
import WindowOrbit25

namespace Local25
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverSymmetry25 OddCoverReplay24 OddCoverReplay25 Finset
noncomputable section
set_option maxRecDepth 40000

theorem independent_checked (b : Fin 2) (i : Fin 39) (j : ℕ) (hj : j ∈ orbit) :
    let e := atPos i.val b.val
    digit e.aux j = 0 ∧
    ∀ u < 12, freeAt e.g (primary e.tag e.g j) b u 0 ≤ part e u j :=
  paid_orbit window b i j hj

theorem common_checked (q : Quad) (i : Fin 39) (j : ℕ) (hj : j ∈ orbit) :
    let e := atPos i.val q.1.val
    (∑ u ∈ range 12, commonAt e.g (primary e.tag e.g j) q u 0) ≤
      ∑ u ∈ range 12, part e u j :=
  joint_orbit window q i j hj
end
end Local25
#print axioms Local25.independent_checked
#print axioms Local25.common_checked
