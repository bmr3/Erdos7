import Perms16

/-! A bit is set for each retained pair. The first component pertains
to the code of seven, the second to the site. Coverage is checked
independently from the procedure that generated the masks. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def rowMask16 (r : Row) : ℕ := if r = 0 then 15591 else 963599
def colMask16 (b : Fin 2) (c : Col) : ℕ :=
  if b = 0 then
    if c = 0 then 37576681185486335671912643363165666837494979240676711043353299347734828206663678942339221464953735739185552827
    else 1013065324433836171511818326096474890383898005918563696287992190842958333730861670831022254625080577530976317985855788681915057949239102261231782870306378141125615482476011969979
  else
    if c = 0 then 37576681185486066583551286507083017077502226521098413727320487607764279383819495407418272297997425118009105299
    else 1013065324433836171511818326096474890383898005918563696287992190842958333730861670561933893268224494881216325233136210384599025137499131712408938646522912321879475034942458551223

def rowOK16 (r u v : Row) :=
  (rowMask16 r).testBit (5*u.val + v.val)

def colOK16 (b : Fin 2) (c : Col) (u v : VertY) :=
  (colMask16 b c).testBit (28*(7*u.1.val+u.2.val) + 7*v.1.val + v.2.val)

def yAct16 (b : Fin 2) (c : Col) (i : Fin 6) (x : VertY) : VertY :=
  (colAction c i x.1,blockAction b c i x.2)

theorem coverRow16 : ∀ r, (r = 0 ∨ r = 2) → ∀ u v, ∃ i : Fin 6,
    rowOK16 r (rowAction r i u) (rowAction r i v) = true := by decide +kernel

theorem coverCol16 : ∀ (b : Fin 2) (c : Col), (c = 0 ∨ c = 1) →
    ∀ u x v y, ∃ i : Fin 6,
      colOK16 b c (yAct16 b c i (u,x)) (yAct16 b c i (v,y)) = true := by decide +kernel

def Canon16 (F : Frame) (v : Row × VertY) (j : Quad) : Prop :=
  rowOK16 F.r j.2.1 v.1 = true ∧ colOK16 F.b F.c j.2.2 v.2 = true

theorem representative16 (F : Frame) (v : Row × VertY) (j : Quad) :
    ∃ T : Reorder F, Canon16 F (T.v16 v) (T.q16 j) := by
  obtain ⟨hr,hc⟩ := form16 _ _ _ F.form
  obtain ⟨i,hi⟩ := coverRow16 F.r hr j.2.1 v.1
  obtain ⟨k,hk⟩ := coverCol16 F.b F.c hc j.2.2.1 j.2.2.2 v.2.1 v.2.2
  exact ⟨reorder16 F i k,hi,hk⟩

end
end OddCoverShape
#print axioms OddCoverShape.coverRow16
#print axioms OddCoverShape.coverCol16
#print axioms OddCoverShape.representative16
