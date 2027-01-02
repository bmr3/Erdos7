import MarkCheck27
namespace FastMark27
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverReplay24 OddCoverReplay25 CommonCorner26 OddCoverBatch21
open OddCoverSymmetry25 Finset
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 2600000
set_option Elab.async false
attribute [local irreducible] price frame16

lemma lookup_eq (i m : ℕ) : lookup i m = prices i m := by
  unfold lookup
  dsimp only
  split
  · next h =>
    unfold cache
    rw [Array.getElem?_eq_getElem (by simpa using h.1),List.getElem_toArray,List.getElem_map,
      List.getElem_range,Option.getD_some,h.2.1,h.2.2]
  · rfl

lemma get_eq (i m n : ℕ) (hn : n < 141) : get (lookup i m) n = slot (price m n) i := by
  rw [lookup_eq]
  unfold prices get
  rw [dif_pos (by simpa using hn),List.getElem_toArray,List.getElem_map,List.getElem_range]

lemma cell_eq (e : Entry) (q : Quad) {u v : ℕ} (hu : u < 12) (hv : v < 9)
    (s : Places) (z : Grid) :
    let F := frame16 (e.g/560)
    let P := primary e.tag e.g e.key u v
    let x := base F q.1 u v s
    cell u v s (mk e q z) = (P z (x z),jump P x ((u+1)*(v+1)) z) := by
  let p := decodeV16 e.key
  let F := frame16 (e.g/560)
  have hx : fx (topX (rowUnit p z) 0) u = topX (rowUnit p z) u := by
    rcases u with _|_|u <;> rfl
  have hy : fy (topY (colUnit F.b p z) 0) v = topY (colUnit F.b p z) v := by
    cases v <;> rfl
  have hl : base F q.1 u v s z ≤ 32 := by
    unfold base
    split_ifs <;> omega
  have he : (u+1)*(v+1) ≤ 12*9 := Nat.mul_le_mul hu hv
  have ha : base F q.1 u v s z + (u+1)*(v+1) < 141 := by omega
  have hb : base F q.1 u v s z < 141 := by omega
  dsimp only [cell,mk]
  unfold base at ha hb
  rw [hx,hy,get_eq _ _ _ hb,get_eq _ _ _ ha]
  rfl

theorem bound (u v : ℕ) (s : Loc) (xs : List Cell) (a b : ℕ) :
    let t := (xs.map fun z => (cell u v s z).1).sum
    a + t + b ≤ score u v s xs a b ∧
      ∀ z ∈ xs, a + t + (cell u v s z).2 ≤ score u v s xs a b := by
  induction xs generalizing a b with
  | nil => simp [score]
  | cons z zs ih =>
    obtain ⟨h,h'⟩ := ih (a+(cell u v s z).1) (max b (cell u v s z).2)
    simp only [List.map_cons,List.sum_cons,score,List.mem_cons]
    constructor
    · omega
    · rintro w (rfl | hw)
      · omega
      · specialize h' w hw
        omega

theorem candidate_le (e : Entry) (q : Quad) {u v : ℕ} (hu : u < 12) (hv : v < 9)
    (s : Places) :
    candidate (frame16 (e.g/560)) (primary e.tag e.g e.key u v) q.1 u v s ≤
      score u v s (cells e q) 0 0 := by
  let F := frame16 (e.g/560)
  let x := base F q.1 u v s
  let P := primary e.tag e.g e.key u v
  let tot := ((cells e q).map fun z => (cell u v s z).1).sum
  have ht : value F P x ≤ tot := by
    unfold value
    change ∑ z ∈ (frame16 (e.g/560)).active, P z (x z) ≤ _
    rw [← Local25.cells_set]
    apply le_trans (Local25.listUpper _ _)
    unfold tot cells
    rw [List.map_map]
    apply le_of_eq
    exact congrArg List.sum (List.map_congr_left fun z _ =>
      (congrArg Prod.fst (cell_eq e q hu hv s z)).symm)
  obtain ⟨ha,hb⟩ := bound u v s (cells e q) 0 0
  have hg : gain F P x ((u+1)*(v+1)) ≤ score u v s (cells e q) 0 0 - tot := by
    apply Finset.sup_le
    intro z hz
    have hm : z ∈ Local25.cells25 e.g := List.mem_toFinset.mp (by rw [Local25.cells_set]; exact hz)
    specialize hb (mk e q z) (List.mem_map.mpr ⟨z,hm,rfl⟩)
    rw [cell_eq e q hu hv s z] at hb
    change 0 + tot + jump P x ((u+1)*(v+1)) z ≤ _ at hb
    omega
  change 0 + tot + 0 ≤ _ at ha
  exact (Nat.add_le_add ht hg).trans (by omega)
end
end FastMark27
#print axioms FastMark27.candidate_le
