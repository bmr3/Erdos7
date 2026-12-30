import Stabilizer15

/-! Identifying cases without examining unused cuts. The representative
and the permutation may be selected after observing the low positions. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
variable {n : ℕ} {F : Frame} {s : ℕ} {D E : Site F}

structure SameSite (s : ℕ) (D E : Site F) : Prop where
  row : D.row = E.row
  col : D.col = E.col
  bl : D.bl = E.bl
  cutX : 0 < s → D.cutX = E.cutX
  cutY : 1 < s → D.cutY = E.cutY

lemma SameSite.vx (h : SameSite s D E) (z : Grid) (i : Row) :
    D.vx s z i = E.vx s z i := by
  by_cases hs : 0 < s
  · simp only [Site.vx,Site.horizontal,h.row,h.cutX hs]
  · simp only [Site.vx,Site.horizontal,h.row,hs,false_and]

lemma SameSite.vy (h : SameSite s D E) (z : Grid) (j : VertY) :
    D.vy s z j = E.vy s z j := by
  by_cases hs : 1 < s
  · simp only [Site.vy,Site.vertical,h.col,h.bl,h.cutY hs]
  · simp only [Site.vy,Site.vertical,h.col,h.bl,hs,false_and]

theorem SameSite.good (h : SameSite s D E) (a b : ℕ) (d : Table n)
    (P : LowPositions n) (W : Rule) (hE : E.good a b d P s W) :
    D.good a b d P s W := by
  simpa only [Site.good,Site.surplus,Site.funds,Site.vertex,layerCharge,Site.layerPair,
    h.vx,h.vy] using hE

def OrbitCases15 : Prop :=
  ∀ (F : Frame) (D : Site F) (P : LowPositions (count compact14)),
    ∃ (T : Reorder F) (E : Site F.standard) (s : ℕ) (W : Rule),
      SameSite s (T.push D) E ∧ E.good 18 12 (depths compact14)
        (T.digits (depths compact14) P) s W

theorem direct_iff_orbits : Direct14 ↔ OrbitCases15 := by
  constructor
  · intro h F D P
    let T := Reorder.refl F
    obtain ⟨s,W,hW⟩ := h F.standard (T.push D) (T.digits (depths compact14) P)
    exact ⟨T,T.push D,s,W,⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩,hW⟩
  · intro h F D P
    obtain ⟨T,E,s,W,hD,hE⟩ := h F D P
    exact ⟨s,T.pull W,T.good D _ _ _ P s W (hD.good _ _ _ _ W hE)⟩

end
end OddCoverShape
#print axioms OddCoverShape.direct_iff_orbits
