import EnvelopeDefs23

/-! Definitions for an isolated build.  Source bodies are unchanged. -/
open Finset OddCoverShape
open scoped Classical
noncomputable section

namespace OddCoverShape
def allowedPlaces (q : Quad) (a b c : Bool) :=
  univ.filter fun r : Places =>
    (a = true → r.1 = q.2.1) ∧ (b = true → r.2.1 = q.2.2.1) ∧
    (c = true → r.2.2 = q.2.2.2) 

end OddCoverShape
namespace OddCoverInteger
def restLoad (F : Frame) (q : Quad) (u v : ℕ) (r : Places) (z : Grid) :=
  1 + q.score F z + (if r.1 = z.1 then u else 0) +
    (if r.2.1 = z.2 then v else 0) + (if r.2.2 = F.block z then v else 0) 

end OddCoverInteger
namespace OddCoverInteger
def secondary (F : Frame) (P : Price) (q : Quad) (u v : ℕ) (y : Grid) (r : Places) :=
  let x := restLoad F q u v r
  let a := (u+1)*(v+1)-1
  value F P x + max (jump P x (1+a) y) (jump P x 1 y + gain F P x a) 

def refined (F : Frame) (P : Price) (q : Quad) (u v : ℕ) (y : Grid) :=
  univ.sup (secondary F P q u v y) 

def joinN (n : ℕ) (g : Bool → ℕ) := g true + n*g false 

def coarse (F : Frame) (P : Price) (q : Quad) (u v : ℕ) :=
  joinN u fun a => joinN v fun b => joinN v fun c =>
    (allowedPlaces q a b c).sup (candidate F P q.1 u v) 

end OddCoverInteger
namespace OddCoverInteger
def denX : ℕ → ℕ
  | 0 => 6
  | 1 => 18
  | n+2 => 3^(n+3) 

def denY : ℕ → ℕ
  | 0 => 20
  | n+1 => 5^(n+2) 

end OddCoverInteger
namespace OddCoverInteger
def up (n d : ℕ) : ℕ := (n+d-1)/d 

def coarseDen (u v : ℕ) := (u+1)*((v+1)*((v+1)*(denX u * denY v))) 

end OddCoverInteger
end
