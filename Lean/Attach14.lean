import Table14
import Normalize13

/-! The remaining analytic bound is on marginalBill, for the actual windows. -/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive OddCoverReserve OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {n a b s : ℕ} {d t : Table n} {F : Frame} {e : Entry}
  {row : ℕ} {rows : List ℕ}

/-- The only remaining estimates after selecting a matching conditioned row
are upper bounds on the marginal bill. -/
def Region.attach (R : Region F d t a b) (hc : Clean d t F)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : R.toSite.Matches s e) (hv : Valid e row) (hr : row ∈ rows)
    (X Y : Grid → Fin 5)
    (hu : (∑ p ∈ window a b s d t F,
        marginalBill (normalize (R.mix s (tableRule h hv X Y))) d t p) ≤
        ∑ k, R.coeff k * amount row k) : Realization rows d t where
  a := a
  b := b
  s := s
  U := window a b s d t F
  m := normalize (R.mix s (tableRule h hv X Y))
  ha := ha
  hb := hb
  ready := prepared_window a b s hc
  row := row
  belongs := hr
  scale := R.coeff
  nonneg := R.coeff_nn
  upper := (sum_le_sum (fun p _ => normalize_bound _ d t p)).trans hu
  lower := (R.reserve_table h hv X Y).ge

end
end OddCoverShape
#print axioms OddCoverShape.Region.attach
