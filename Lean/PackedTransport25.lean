import Pointwise25
import PriceData21

/-! Lift equality at 141 possible loads to the two complete maxima in
the 39 packed continuations. Applies to raw payment tables before forming
increments; the gain differences need no monotonicity hypothesis. -/
namespace OddCoverSymmetry25
open Finset OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open scoped Classical
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 900000
attribute [local irreducible] frame16 OddCoverBatch21.price

def lane (i : Fin 39) (a n : ℕ) :=
  OddCoverBatch21.slot (OddCoverBatch21.price a n) i.val

theorem active_mass {g : ℕ} {z : Grid} (hz : z ∈ (frame16 (g/560)).active) :
    mass g z.1 z.2 ∈ choices := by
  have h : mass g z.1 z.2 = 154 - OddCoverPacked.cut18 g (frame16 (g/560)) z := by
    simp only [Frame.active,cells,mem_filter] at hz
    exact if_pos hz.2
  rw [h]
  have chk : ∀ t : Fin 5, 154-(42*t.val-49) ∈ choices := by decide +kernel
  let k := if g%2 = 0 then 0 else (decodeQ16 (g/2%280)).score (frame16 (g/560)) z
  have hk : k ≤ 4 := by
    unfold k
    split
    · decide
    · exact Quad.score_le ..
  exact chk ⟨k,by omega⟩

/-- The two premises have the forms of scaled_eq and price_eq, respectively. -/
theorem agree_packed (g : ℕ) (P : Table) (p : Places) (i : Fin 39) (C : ℕ → Curve)
    (hs : ∀ u v r c, cell (frame16 (g/560)) (P u v) (r,c) =
      fun n => factor (frame16 (g/560)) p u v (r,c) * C (mass g r c) n)
    (hp : ∀ a ∈ choices, ∀ n ≤ 140, lane i a n = C a n) :
    Agree g P (rate g (lane i) p) := by
  intro u _ v _ z hz n hn
  have h0 := congrFun (hs u v z.1 z.2) n
  simp only [rate,hp _ (active_mass hz) n hn]
  simpa only [cell,if_pos hz] using h0

theorem packed_bill (g : ℕ) (p : Places) (i : Fin 39) {P : Table}
    (h : Agree g P (rate g (lane i) p)) :
    (∀ q, markedBill g P q = markedBill g (rate g (lane i) p) q) ∧
    (∀ b, branchBill g P b = branchBill g (rate g (lane i) p) b) :=
  ⟨h.marked,h.branch⟩

/-- Compare a source vertex and a different representative, moving the
primary mark along with the source vertex. -/
theorem Action.packed_at {g : ℕ} (T : Action g) (p : Places) (i : Fin 39) {P : Table}
    (h : Agree g P (rate g (lane i) p)) :
    (∀ q, markedBill g P q = markedBill g (rate g (lane i) (T.move p)) (T.mark q)) ∧
    (∀ b, branchBill g P b = branchBill g (rate g (lane i) (T.move p)) b) :=
  ⟨fun q => (h.marked q).trans (T.marked_eq _ _ _),
    fun b => (h.branch b).trans (T.branch_eq _ _ _)⟩

theorem Action.packed_peaks {g : ℕ} (T : Action g) (p : Places) (i : Fin 39) {P : Table}
    (h : Agree g P (rate g (lane i) p)) :
    univ.sup (markedBill g P) = common g (lane i) (T.move p) ∧
    univ.sup (branchBill g P) = independent g (lane i) (T.move p) :=
  ⟨sup_univ25 T.mark (T.packed_at p i h).1,
    Finset.sup_congr rfl fun b _ => (T.packed_at p i h).2 b⟩

end
end OddCoverSymmetry25
#print axioms OddCoverSymmetry25.agree_packed
#print axioms OddCoverSymmetry25.Action.packed_peaks
