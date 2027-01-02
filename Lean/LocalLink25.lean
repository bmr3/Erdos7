import LocalMax25
import Pay25
import Split24x000

namespace Local25
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverBatch21 OddCoverSymmetry25 OddCoverReplay24 OddCoverReplay25
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] price entriesSplit24x000

def atPos (i b : ℕ) : Entry := (entriesSplit24x000[2*i+b]?).getD ⟨0,0,0,0,[]⟩
def amountAt (e : Entry) (u : ℕ) := digit (clean ((e.amounts[u]?).getD 0)) 0

def links (b u D : ℕ) : Bool := (List.range 39).all fun i =>
  let e := atPos i b
  e.g == 0 && e.key == b && digit e.aux 0 == 0 && plane e.tag == i &&
    up (slot D i) (denX u * denY 0) == amountAt e u

def PaidAt (b : Fin 2) (u : ℕ) : Prop :=
  ∀ i : Fin 39, let e := atPos i.val b.val
    e.g = 0 ∧ e.key = b.val ∧ digit e.aux 0 = 0 ∧ plane e.tag = i.val ∧
    freeAt e.g (primary e.tag e.g 0) b u 0 ≤ amountAt e u

theorem bridge {b : Fin 2} {u D : ℕ} (hs : scan 0 (decodeV16 0) b u 0 D = true)
    (hl : links b.val u D = true) : PaidAt b u := by
  intro i
  simp only [links,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨hg,hb⟩,hz⟩,hp⟩,hq⟩ := hl i.val (List.mem_range.mpr i.isLt)
  refine ⟨hg,hb,hz,hp,?_⟩
  dsimp only
  rw [hg,← hq]
  have he : curve (atPos i.val b.val).tag = lane i := by
    funext a n
    simp only [curve,lane,hp]
  rw [primary,he]
  exact scan_sound hs i
end
end Local25
#print axioms Local25.bridge
