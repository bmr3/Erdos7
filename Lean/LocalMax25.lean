import LocalProof25
namespace Local25
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverBatch21 OddCoverSymmetry25 Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] price frame16

theorem cells_set (g : ℕ) : (cells25 g).toFinset = (frame16 (g/560)).active := by
  ext z
  rcases z with ⟨i,c⟩
  simp [cells25,present_iff]

theorem marks_full (p : Places) : p ∈ marks := by
  rcases p with ⟨i,c,t⟩
  refine List.mem_map.mpr ⟨28*i.val+7*c.val+t.val, List.mem_range.mpr (by omega),?_⟩
  simp only [decodeV16,Prod.mk.injEq,Fin.ext_iff]
  omega

lemma listUpper (f : Grid → ℕ) (l : List Grid) :
    ∑ z ∈ l.toFinset, f z ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hz : z ∈ zs.toFinset
    · rw [Finset.insert_eq_of_mem hz]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hz]
      exact Nat.add_le_add_left ih _

theorem scan_candidate {g : ℕ} {p : Places} {b : Fin 2} {u v D : ℕ}
    (h : scan g p b u v D = true) (i : Fin 39) (s : Places) :
    candidate (frame16 (g/560)) (rate g (lane i) p u v) b u v s ≤ slot D i.val := by
  have ht := List.all_eq_true.mp h s (marks_full s)
  obtain ⟨hs,a,ha,hb⟩ := sound ht i.isLt
  let P := rate g (lane i) p u v
  let F := frame16 (g/560)
  let x := base F b u v s
  let f := packed g p b u v s
  have hm (z : Grid) (hz : z ∈ cells25 g) : f z ∈ (cells25 g).map f :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have h₀ : value F P x ≤ ((cells25 g).map (fun z => slot (before (f z)) i.val)).sum := by
    unfold value
    change ∑ z ∈ (frame16 (g/560)).active, P z (x z) ≤ _
    rw [← cells_set]
    apply le_trans (listUpper _ _)
    have he : (cells25 g).map (fun z => P z (x z)) =
        (cells25 g).map (fun z => slot (before (f z)) i.val) := by
      apply List.map_congr_left
      exact fun z hz => (small_slots (hs (f z) (hm z hz)) i.isLt).1.1.symm
    exact (congrArg List.sum he).le
  have h₁ : gain F P x ((u+1)*(v+1)) ≤ a := by
    apply Finset.sup_le
    intro z hz
    have hz' : z ∈ cells25 g := List.mem_toFinset.mp (by rw [cells_set]; exact hz)
    have hj := hb (f z) (hm z hz')
    have hz0 := small_slots (hs (f z) (hm z hz')) i.isLt
    rw [hz0.1.1,hz0.2.1] at hj
    exact hj
  rw [List.map_map] at ha
  exact le_trans (Nat.add_le_add h₀ h₁) ha.le

theorem scan_sound {g : ℕ} {p : Places} {b : Fin 2} {u v D : ℕ}
    (h : scan g p b u v D = true) (i : Fin 39) :
    freeAt g (rate g (lane i) p) b u v ≤ up (slot D i.val) (denX u * denY v) := by
  unfold freeAt up
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Finset.sup_le fun s _ =>
    scan_candidate h i s) _) _
end
end Local25
#print axioms Local25.scan_sound
