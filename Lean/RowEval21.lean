import RowData21
import TailInner21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
open OddCoverFree21

def rowField (g : ℕ) (b : Fin 2) (s : Places) (z : Grid) :=
  rowOffer (pattern g b s z) z.1.val

def rowScore (g : ℕ) (b : Fin 2) (s : Places) :=
  let f := rowField g b s
  (grid.map fun z => (f z).1).sum + maximum grid (fun z => (f z).2)

def rowMarks (g : ℕ) :=
  (List.finRange 5).flatMap fun i => (picked g true (0,0)).map fun y => (i,y)

def rowOpt (g : ℕ) (b : Fin 2) := maximum (rowMarks g) (rowScore g b)

def rowLevel (t x v : ℕ) :=
  round39 (4*block t (8*x+v)) (denX 0 * denY (v+1))
def rowTotal (t x : ℕ) := sumN (rowLevel t x) 8

theorem rowLevel_ok {t x v i : ℕ} (h : Bounded t (21*M)) (hx : x < 5)
    (hv : v < 8) (hi : i < 39) :
    up (4 * slot t (i+39*(8*x+v))) (denX 0*denY (v+1)) = slot (rowLevel t x v) i ∧
    slot (rowLevel t x v) i < K := by
  have hw (j : ℕ) (hj : j ≤ i) : 4 * slot (block t (8*x+v)) j < K := by
    rw [slot_block _ _ (hj.trans_lt hi)]
    have he := h (j+39*(8*x+v)) (by unfold size; omega)
    unfold K M at *
    omega
  have hm (j : ℕ) (hj : j ≤ i) :
      slot (4 * block t (8*x+v)) j = 4 * slot (block t (8*x+v)) j :=
    slot_mul fun k hk => (hw k (hk.trans hj)).trans (by decide)
  have den : denX 0*denY (v+1) ≤ 1099511627776 := by interval_cases v <;> decide
  have res := round_ok (x:=4*block t (8*x+v)) (fun j hj => by rw [hm j hj];exact hw j hj)
    hi (Nat.mul_pos (denX_pos _) (denY_pos _)) den
  rw [hm i le_rfl,slot_block _ _ hi] at res
  exact res

theorem rowTotal_ok {t x i : ℕ} (h : Bounded t (21*M)) (hx : x < 5) (hi : i < 39) :
    slot (rowTotal t x) i = sumN (fun v => slot (rowLevel t x v) i) 8 :=
  (sum_ok (i:=i) (k:=K) (n:=8) (rowLevel t x)
    (fun v hv j hj => (rowLevel_ok h hx hv (hj.trans_lt hi)).2.le) (by decide) i le_rfl).1

end
end OddCoverBatch21
