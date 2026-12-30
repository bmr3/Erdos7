import LayerKeys17

/-! The eight Boolean choices reduce to one base array and seven
coordinate projections. A coordinate contributes to the projection only
when its nontrivial weight is positive. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

theorem allowed_eq (q : Marks) (x y z : Bool) (t : Field3) :
    (allowedPlaces q x y z).sup t = filter3 t x y z q.2 := by
  refine le_antisymm (Finset.sup_le ?_) (filter3_le.mpr ?_)
  · intro r hr
    have h := (mem_filter.mp hr).2
    exact filter3_le.mp le_rfl r h.1 h.2.1 h.2.2
  · intro r hx hy hz
    exact le_sup (f:=t) (mem_filter.mpr ⟨mem_univ r,hx,hy,hz⟩)

def combine (t : Field3) (u v : ℕ) (p : Cube) :=
  let tx := mergeX t
  let ty := mergeY t
  let txy := mergeY tx
  let a := t p + u * tx p
  let b := ty p + u * txy p
  let c := mergeZ t p + u * mergeZ tx p
  let d := mergeZ ty p + u * mergeZ txy p
  a + v*(b+c+v*d)

lemma combine_eq (t : Field3) (u v : ℕ) (p : Cube) :
    combine t u v p =
      joinN u fun x => joinN v fun y => joinN v fun z => filter3 t x y z p := by
  simp only [combine,joinN,filter3,if_false,if_true,Bool.false_eq_true]
  ring

theorem coarse_eq (F : Frame) (P : Price) (j : Marks) (u v : ℕ) :
    coarse F P j u v = combine (candidate F P j.1 u v) u v j.2 := by
  simp only [coarse,combine_eq,allowed_eq]

def project (t : Field3) (u v : ℕ) (p : Cube) :=
  if v = 0 then (if u = 0 then t p else t p + u*mergeX t p)
  else if u = 0 then
    t p + v*(mergeY t p + mergeZ t p + v*mergeZ (mergeY t) p)
  else combine t u v p

lemma project_eq (t : Field3) (u v : ℕ) (p : Cube) :
    project t u v p = combine t u v p := by
  unfold project
  split_ifs <;> simp_all [combine]

theorem first_projection {F : Frame} (S : Site F) (s : ℕ)
    (k : Fin 140) (P : Price) (j : Marks) (u v : ℕ) :
    OddCoverInteger.first S s k P j u v =
    up (project (candidate F (weighted S s k P u v) j.1 u v) u v j.2) (coarseDen u v) := by
  rw [OddCoverInteger.first,coarse_eq,project_eq]

theorem refined_projection (F : Frame) (P : Price) (j : Marks) (u v : ℕ) (y : Grid) :
    refined F P j u v y = cubeMax (secondary F P j u v y) := by
  rw [refined]
  refine le_antisymm (Finset.sup_le ?_) (cubeMax_le.mpr ?_)
  · exact fun r _ => cubeMax_le.mp le_rfl r
  · exact fun r => le_sup (mem_univ r)

end
end OddCoverAxes
#print axioms OddCoverAxes.coarse_eq
#print axioms OddCoverAxes.first_projection
#print axioms OddCoverAxes.refined_projection
