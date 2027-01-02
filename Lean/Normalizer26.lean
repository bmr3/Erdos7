import OrbitDefs26
namespace OddCoverBridge26
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverCols20
open OddCoverSymmetry25 OddCoverReplay25 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option Elab.async false

lemma nz (g : ℕ) (i : Row) (c : Col) :
    mass g i c ≠ 0 ↔ (i,c) ∈ (frame16 (g/560)).active := by
  rw [← present_iff]
  let F := frame16 (g/560)
  by_cases ha : present F i c
  · have he : mass g i c = 154 - OddCoverPacked.cut18 g F (i,c) := if_pos ha
    rw [he,iff_true_intro ha,iff_true]
    have h := (decodeQ16 (g/2%280)).score_le F (i,c)
    let k := if g%2 = 0 then 0 else (decodeQ16 (g/2%280)).score F (i,c)
    have hk : k < 5 := by unfold k; split <;> omega
    exact (show ∀ t : Fin 5, 154-(42*t.val-49) ≠ 0 by decide +kernel) ⟨k,hk⟩
  · have he : mass g i c = 0 := if_neg ha
    rw [he]
    exact iff_of_false (by simp) ha

def swapR (x y j : Row) := if j=x then y else if j=y then x else j
lemma self_inverse : ∀ x y j, swapR x y (swapR x y j) = j := by decide +kernel
def exchange (x y : Row) : Row ≃ Row where
  toFun := swapR x y
  invFun := swapR x y
  left_inv := self_inverse x y
  right_inv := self_inverse x y

lemma ex_eq {α : Type} (f : Row → α) (x y : Row) (h : f x = f y) (j : Row) :
    f (exchange x y j) = f j := by
  change f (swapR x y j) = _
  unfold swapR
  split
  · next he => rw [he,h]
  · split
    · next he => rw [he,h]
    · rfl

lemma row_and_col (g : ℕ) (x : Row) (y : VertY) :
    ∃ T : Action g, T.move (x,y) = normalize g (x,y) := by
  let i := leader19 g x
  obtain ⟨hb,hm⟩ := (twins_iff19 ..).mp (leader_spec19 g x)
  have br := ex_eq branch x i hb
  let F := frame16 (g/560)
  obtain ⟨k,hk,hy⟩ : ∃ k : Fin 6, permit (kind g) k = true ∧ act F.b k y = repY g y := by
    by_cases h : y ∈ ys g
    · refine ⟨0,?_,?_⟩
      · simp [permit]
      · rw [repY_fixed h]
        exact (show ∀ b y, act b 0 y = y by decide +kernel) F.b y
    · exact ⟨shift g y,(shift_ok g y).1,(if_neg h).symm⟩
  have hh (j : Row) (c : Col) : mass g (exchange x i j) (colPerm16 0 k c) = mass g j c :=
    (mass_act hk _ _).trans (ex_eq (fun a => mass g a c) x i (hm c) j)
  let T : Action g := {
    rows := exchange x i
    cols := colPerm16 0 k
    blocks := blockPerm16 F.b 0 k
    side := br
    active := fun j c => by rw [← nz,← nz,hh]
    block := fun j c hc => by
      simp only [Frame.block,br]
      exact block_ok F.b k _ _ (mem_filter.mp hc).2.1
    mass := hh }
  refine ⟨T,?_⟩
  change (swapR x i x,act F.b k y) = (i,repY g y)
  rw [hy,swapR,if_pos rfl]

theorem normalize_action (g : ℕ) : Normalizes g (normalize g) := by
  rintro ⟨x,y⟩
  exact row_and_col g x y

theorem normalize_fixed {g : ℕ} {x : Row} {y : VertY}
    (hx : x ∈ leaders19 g) (hy : y ∈ ys g) : normalize g (x,y) = (x,y) := by
  rw [normalize,leader_fixed19 hx,repY_fixed hy]

end
end OddCoverBridge26
#print axioms OddCoverBridge26.normalize_action
