import Wide26
/-! One 312-field comparison covers eight vertical levels and all 39 tariffs.
The prices in a table depend on three indicators, independent of the level. -/
namespace Panel26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset Wide26
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000
set_option Elab.async false

abbrev Book := ℕ → ℕ × ℕ
def code (b : Fin 2) (s : Places) (z : Grid) : ℕ :=
  (if b = branch z.1 then 6 else 0) +
  (if s.1 = z.1 then 3 else 0) +
  (if s.2.1 = z.2 then 1 else 0) +
  (if s.2.2 = (frame16 0).block z then 1 else 0)

def arg (u t v : ℕ) := 1 + t/6 + (t/3%2)*(u+1) + (t%3)*(v+1)
def slice (w l : ℕ) := (w >>> (4992*l)) % (2^4992)
def tableCheck (u : ℕ) (T : Book) :=
  (List.range 12).all fun t => (List.range 8).all fun l =>
    let n := arg u t (l+1)
    slice (T t).1 l == price 154 n &&
    slice (T t).2 l == price 154 (n+(u+1)*(l+2))
def item (x : Row) (b : Fin 2) (u : ℕ) (T : Book) (s : Places) (z : Grid) : Triple :=
  (topX (if x = z.1 then 3 else 0) u * 4, T (code b s z))
def panel (x : Row) (b : Fin 2) (u : ℕ) (T : Book) (D : ℕ) :=
  Local25.marks.all fun s => checkBill ((Local25.cells25 0).map (item x b u T s)) D
end
end Panel26
