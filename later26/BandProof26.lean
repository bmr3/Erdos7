import Bands26
namespace OddCoverTail26
open OddCoverReserve OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option Elab.async false
attribute [local irreducible] frame16 index coefficient continuation

lemma x_clip (x u : ℕ) : numX x (min u 2) = numX x u := by
  rcases u with _|_|u
  · rfl
  · rfl
  · rw [min_eq_right (by omega : 2 ≤ u+2)];rfl

lemma y_clip (x u : ℕ) : numY x (min u 1) = numY x u := by
  cases u with
  | zero => rfl
  | succ u => rw [min_eq_right (by omega : 1 ≤ u+1)];rfl

lemma flat_clip (s lead p u v : ℕ) (z : Grid) :
    flat s lead p (min u 2) (min v 1) z = flat s lead p u v z := by
  simp only [flat,x_clip,y_clip]

theorem flat_eq {s lead : ℕ} {e : Entry} (he : homogeneous s lead e = true)
    (p u v : ℕ) (z : Grid) (hz : z ∈ (frame16 (560*s/560)).active) (n : ℕ) :
    (site e p).mid 33 u v z n = flat s lead p u v z * (C * (n-1)) := by
  simp only [homogeneous,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,bne_iff_ne] at he
  obtain ⟨⟨hs,hl⟩,hc⟩ := he
  obtain ⟨⟨h,hh⟩,hy⟩ := hc z (List.mem_toFinset.mp (by rw [Local25.cells_set]; exact hz))
  change factor e p u v z * continuation (tag 33) e z n = _
  rw [show tag 33 = 134 by decide +kernel,linear h]
  rw [hs] at hh hy
  simp only [factor,if_neg hh,if_neg hy,Nat.add_zero,hl,hs,flat]

lemma mode_bound {s lead p : ℕ} {xs : List Band} (h : modeOK s lead p xs = true)
    (u v : ℕ) :
    (∀ z ∈ (frame16 (560*s/560)).active, coeff (read xs u v) z = flat s lead p u v z) ∧
    validTot (560*s) (coeff (read xs u v)) (read xs u v).sums = true := by
  simp only [modeOK,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  have hx := h (min u 2) (List.mem_range.mpr (by omega)) (min v 1) (List.mem_range.mpr (by omega))
  have hr : read xs (min u 2) (min v 1) = read xs u v := by simp [read,mode]
  simp only [hr,flat_clip] at hx
  refine ⟨fun z hz => hx.1 z (List.mem_toFinset.mp ?_),hx.2⟩
  rw [Local25.cells_set];exact hz

theorem layer {s lead p : ℕ} {xs : List Band} {e : Entry}
    (he : homogeneous s lead e = true) (h : modeOK s lead p xs = true)
    (b : Fin 2) (u v : ℕ) :
    freeAt (560*s) ((site e p).mid 33) b u v ≤ raw xs b u v := by
  obtain ⟨hx,hg⟩ := mode_bound h u v
  unfold freeAt raw up OddCoverInteger.up
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Finset.sup_le
  intro r _
  apply bound hg
  intro z hz n
  rw [hx z hz,flat_eq he p u v z hz]

lemma fin_list (n : ℕ) (f : ℕ → ℕ) : ∑ i ∈ range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]
    simp

theorem paid_peak {s lead p amt : ℕ} {xs : List Band} {e : Entry}
    (he : homogeneous s lead e = true) (h : paid s lead p amt xs = true) :
    peak (560*s) ((site e p).mid 33) ≤ amt := by
  simp only [paid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,h0⟩,h1⟩ := h
  unfold peak
  apply Finset.sup_le
  intro q _
  have hb : branchSum xs q.1 ≤ amt := by
    rcases (show q.1 = 0 ∨ q.1 = 1 by omega) with h|h
    · rw [h];exact h0
    · rw [h];exact h1
  refine (Nat.min_le_left _ _).trans ((marked_le_branch _ _ q).trans ?_)
  apply le_trans (layer_mono _ _ (layer he hm q.1))
  simp only [overLayers,fin_list]
  exact hb

end
end OddCoverTail26
#print axioms OddCoverTail26.paid_peak
