import EnvelopeDefs23
/- Verbatim formulas from Inc16.lean and Choices16.lean at e5b4087. -/
namespace OddCoverInteger
open Finset OddCoverShape
noncomputable section

def restLoad (F : Frame) (q : Quad) (u v : ℕ) (r : Places) (z : Grid) :=
  1 + q.score F z + (if r.1 = z.1 then u else 0) +
    (if r.2.1 = z.2 then v else 0) + (if r.2.2 = F.block z then v else 0)

def secondary (F : Frame) (P : Price) (q : Quad) (u v : ℕ) (y : Grid) (r : Places) :=
  let x := restLoad F q u v r
  let a := (u+1)*(v+1)-1
  value F P x + max (jump P x (1+a) y) (jump P x 1 y + gain F P x a)

def refined (F : Frame) (P : Price) (q : Quad) (u v : ℕ) (y : Grid) :=
  univ.sup (secondary F P q u v y)

end
end OddCoverInteger
