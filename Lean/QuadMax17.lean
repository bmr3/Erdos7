import AxisPacked17
import Fuel17
import BaseInteger16

/-! One maximum over two packed 140-vertex words is the maximum
over the full space of 280 quadruples. -/
namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

lemma index_lt (p : Point17) : index p < 140 := by
  unfold index
  omega

lemma exists_index {i : ℕ} (hi : i < 140) : ∃ p : Point17, index p = i := by
  refine ⟨(⟨i/28,by omega⟩,⟨i/7%4,by omega⟩,⟨i%7,by omega⟩),?_⟩
  dsimp only [index]
  omega

def quadMax (X : Fin 2 → ℕ) := slot (gridMax (laneMax (X 0) (X 1))) 0

theorem quadMax_le {X : Fin 2 → ℕ} {u : ℕ} (h : ∀ i, Bounded (X i) Half) :
    quadMax X ≤ u ↔ ∀ q : Quad, slot (X q.1) (index q.2) ≤ u := by
  have hb : Bounded (laneMax (X 0) (X 1)) Half := by
    intro i hi
    rw [slot_laneMax (h 0) (h 1) hi]
    exact max_lt (h 0 i hi) (h 1 i hi)
  rw [quadMax,gridMax_le hb (by decide)]
  constructor
  · intro hw q
    have hq := hw _ (index_lt q.2)
    rw [slot_laneMax (h 0) (h 1) (index_lt q.2),max_le_iff] at hq
    rcases (show q.1 = 0 ∨ q.1 = 1 by omega) with h0|h1
    · rw [h0]
      exact hq.1
    · rw [h1]
      exact hq.2
  · intro hw i hi
    rw [slot_laneMax (h 0) (h 1) hi,max_le_iff]
    obtain ⟨p,rfl⟩ := exists_index hi
    exact ⟨hw (0,p),hw (1,p)⟩

theorem rawPeak_le_quadMax {F : Frame} {U V : ℕ} {P : Price} {r : Places}
    {X : Fin 2 → ℕ} (hb : ∀ i, Bounded (X i) Half)
    (hs : ∀ q : Quad, rawShort F U V P q r ≤ slot (X q.1) (index q.2)) :
    rawPeak F U V P r ≤ quadMax X := by
  have hu := (quadMax_le (u:=quadMax X) hb).mp (le_refl _)
  exact Finset.sup_le (fun q _ => (hs q).trans (hu q))

theorem rawPeak_eq_quadMax {F : Frame} {U V : ℕ} {P : Price} {r : Places}
    {X : Fin 2 → ℕ} (hb : ∀ i, Bounded (X i) Half)
    (hs : ∀ q : Quad, rawShort F U V P q r = slot (X q.1) (index q.2)) :
    rawPeak F U V P r = quadMax X := by
  refine le_antisymm (rawPeak_le_quadMax hb (fun q => (hs q).le)) ((quadMax_le hb).mpr ?_)
  intro q
  rw [← hs q]
  exact le_sup (f:=fun p : Quad => rawShort F U V P p r) (mem_univ q)

end
end OddCoverPacked
#print axioms OddCoverPacked.quadMax_le
#print axioms OddCoverPacked.rawPeak_le_quadMax
#print axioms OddCoverPacked.rawPeak_eq_quadMax
