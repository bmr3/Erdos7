import Envelope26
namespace OddCoverTail26
open OddCoverReserve OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false

def flat (s lead vtx u v : ℕ) (z : Grid) :=
  let l := decodeV16 lead
  let p := decodeV16 vtx
  let F := frame16 s
  let x := (if l.1 = z.1 then 2 else 0) + (if p.1 = z.1 then 1 else 0)
  let y := (if l.2.1 = z.2 then 4 else 0) + (if l.2.2 = F.block z then 4 else 0) +
    (if p.2.1 = z.2 then 1 else 0) + (if p.2.2 = F.block z then 1 else 0)
  numX x u * numY y v

def homogeneous (s lead : ℕ) (e : Entry) :=
  e.shape == s && e.first == lead &&
  (Local25.cells25 (560*s)).all fun z =>
    central e z && (e.h != index e.shape z) && (e.l != index e.shape z)

structure Band where
  vector : ℕ
  sums : Tot

def coeff (a : Band) (z : Grid) := (a.vector >>> (8*(4*z.1.val+z.2.val))) % 256

def mode (u v : ℕ) := 2*(min u 2) + min v 1

def read (xs : List Band) (u v : ℕ) := (xs[mode u v]?).getD ⟨0,⟨0,0,0,0,0,0⟩⟩

def modeOK (s lead p : ℕ) (xs : List Band) :=
  (List.range 3).all fun u => (List.range 2).all fun v =>
    let a := read xs u v
    (Local25.cells25 (560*s)).all (fun z => coeff a z == flat s lead p u v z) &&
      validTot (560*s) (coeff a) a.sums

def raw (xs : List Band) (b : Fin 2) (u v : ℕ) :=
  up (envelope (read xs u v).sums b u v) (OddCoverInteger.denX u*OddCoverInteger.denY v)

def branchSum (xs : List Band) (b : Fin 2) :=
  ((List.range 12).map fun u => ((List.range 9).map (raw xs b u)).sum).sum

def paid (s lead p bound : ℕ) (xs : List Band) :=
  modeOK s lead p xs && decide (branchSum xs 0 ≤ bound) && decide (branchSum xs 1 ≤ bound)

end
end OddCoverTail26
