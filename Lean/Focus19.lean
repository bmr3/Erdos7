import Paths19

/-! A column accepting all transfers in each row reduces the column/block
choice to two marks. The side of the selected block stays unchanged. -/
namespace OddCoverRows19
open OddCoverLive OddCoverShape
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def side (b : Fin 2) (k : Block) : Fin 2 :=
  if k.val < 3 + b.val then 0 else 1

def focus (b : Fin 2) (j : Col) (e : Fin 2) : VertY :=
  (j,blockNumber b (e,j))

private def toColumn (j : Col) : BRule := fun _ i c _ => !(i == j) && c == j

private def gather (b : Fin 2) (j : Col) (s : VertY) (r : Row) : Path19 :=
  ((List.finRange 4).filter fun c => !(c == j) && !(marks19 b s r c == 0)).map fun c => (c,j)

theorem side_focus : ∀ (b : Fin 2) (j : Col) (e : Fin 2), j ≠ 0 →
    side b (focus b j e).2 = e := by decide +kernel

theorem focus_ne (b : Fin 2) (j : Col) (hj : j ≠ 0) : focus b j 0 ≠ focus b j 1 := by
  intro h
  have he := congrArg (fun s : VertY => side b s.2) h
  simp only [side_focus b j _ hj] at he
  exact absurd he (by decide)

private theorem gather_ok : ∀ (b : Fin 2) (j : Col), j ≠ 0 → ∀ s : VertY,
    checkPaths b (toColumn j) s (focus b j (side b s.2)) (gather b j s) = true := by
  decide +kernel

theorem focus_reach {F : Frame} {A : Rule} {j : Col} (hj : j ≠ 0)
    (h : ∀ i c k, c ≠ j → A i c j k) (s : VertY) :
    Reaches F A s (focus F.b j (side F.b s.2)) := by
  refine checkPaths_sound ?_ (gather_ok F.b j hj s)
  intro r c d k hd
  obtain ⟨hc,e⟩ := Bool.and_eq_true_iff.mp hd
  have e : d = j := beq_iff_eq.mp e
  exact e.symm ▸ h r c k (by simpa using hc)

end
end OddCoverRows19
#print axioms OddCoverRows19.focus_reach
#print axioms OddCoverRows19.focus_ne
