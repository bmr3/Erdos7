import VerticalProof27
import Boundary25
import Refined25
namespace Vertical27
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset Wide26
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000
set_option Elab.async false
attribute [local irreducible] price frame16

lemma at_mark (w : Test) (s : Places) (he : s.1 = w.r) :
    id s < 28 ∧ mark w (id s) = s := by
  obtain ⟨x,c,b⟩ := s
  simp only [id,mark,decodeV16,Prod.mk.injEq,Fin.ext_iff] at he ⊢
  omega

lemma slot_bound {a b i : ℕ} (hi : i < width) (h : fits a = true)
    (ho : subok a b = true) : slot a i ≤ slot b i := by
  have hh := okSlot ho hi (fun _ hj => (fits_slot h (hj.trans_lt hi)).trans (by decide))
  rw [hh]; exact Nat.le_add_right .. 

lemma compare {w : Test} {T : Book} (h : good T w = true)
    (ht : correct T = true) {j : ℕ} (hj : j < 8)
    (i : Fin 39) (p : Places) (hp : w.x = p.1)
    (s : Places) (hs : s.1 = w.r) :
    let y := candidate (frame16 (w.g/560)) (rate w.g (lane i) p 0 (j+1)) w.b 0 (j+1) s
    let l := 39*j+i.val
    y ≤ slot (read w.point (id s)) l ∧ y ≤ slot (read w.col s.2.1.val) l ∧
    y ≤ slot (read w.block s.2.2.val) l ∧ y ≤ slot w.full l := by
  have hi : 39*j+i.val < width := by unfold width;omega
  obtain ⟨h0,h1⟩ := at_mark w s hs
  simp only [good,Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.2 _ (List.mem_range.mpr h0)
  simp only [upper,Bool.and_eq_true,h1,hp] at h2
  obtain ⟨⟨⟨⟨hd,hc⟩,hb⟩,hf⟩,hh⟩ := h2
  have hv := point h.1.1 ht p w.b s hh hj i
  exact ⟨hv,hv.trans (slot_bound hi hd hc),hv.trans (slot_bound hi hd hb),
    hv.trans (slot_bound hi hd hf)⟩

theorem coarse_bound {w : Test} {T : Book} (h : good T w = true)
    (ht : correct T = true) {j : ℕ} (hj : j < 8)
    (i : Fin 39) (p : Places) (hp : w.x = p.1)
    (q : Quad) (hb : q.1 = w.b) (hr : q.2.1 = w.r) :
    coarse (frame16 (w.g/560)) (rate w.g (lane i) p 0 (j+1)) q 0 (j+1) ≤
      ceiling w q.2 (j+1) (39*j+i.val) := by
  simp only [coarse,joinN,Nat.zero_mul,Nat.add_zero,hb,project_all,ceiling]
  have bound := compare h ht hj i p hp
  refine Nat.add_le_add (Nat.add_le_add (bound q.2 hr).1 (Nat.mul_le_mul_left _ ?_))
      (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ ?_)))
  · refine Finset.sup_le fun s hs => ?_
    have ha := (mem_filter.mp hs).2
    have hh := (bound s ((ha.1 rfl).trans hr)).2.1
    rw [ha.2.1 rfl] at hh
    exact hh
  · refine Finset.sup_le fun s hs => ?_
    have ha := (mem_filter.mp hs).2
    have hh := (bound s ((ha.1 rfl).trans hr)).2.2.1
    rw [ha.2.2 rfl] at hh
    exact hh
  · exact Finset.sup_le fun s hs =>
      (bound s (((mem_filter.mp hs).2.1 rfl).trans hr)).2.2.2

lemma ceiling_le {a d b : ℕ} (hd : 0 < d) : up a d ≤ b ↔ a ≤ d*b := by
  unfold up
  rw [Nat.div_le_iff_le_mul hd,Nat.mul_comm b d]
  omega

lemma arithmetic {a c H m d D b : ℕ} (hd : 0 < d) (hm : 0 < m) (ha : a ≤ c)
    (hH : H ≤ d * b) (hD : D = m * d) (hb : up a D ≤ b) :
    up a D + (m*H-c)/D ≤ b := by
  have ht : 0 < D := by rw [hD]; exact Nat.mul_pos hm hd
  by_cases h : c ≤ m*H
  · let k := (m*H-c)/D
    have hx : k*D ≤ m*H-c := Nat.div_mul_le_self _ _
    have hy : m*H ≤ D*b := by
      rw [hD,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hH
    have hl : a + D*k ≤ D*b := by rw [Nat.mul_comm D k];omega
    have hkb : k ≤ b := Nat.le_of_mul_le_mul_left (by omega : D*k ≤ D*b) ht
    have hp : up a D ≤ b-k := by
      apply (ceiling_le ht).mpr
      rw [Nat.mul_sub]
      omega
    change up a D + k ≤ b
    omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.zero_div,Nat.add_zero]
    exact hb

theorem deduct {w : Test} {T : Book} (h : good T w = true)
    (ht : correct T = true) {j : ℕ} (hj : j < 8)
    (i : Fin 39) (p : Places) (hp : w.x = p.1)
    (q : Quad) (hb : q.1 = w.b) (hr : q.2.1 = w.r) :
    commonAt w.g (rate w.g (lane i) p) q 0 (j+1) + saving w q.2 i.val j ≤
      freeAt w.g (rate w.g (lane i) p) q.1 0 (j+1) := by
  have hh := coarse_bound h ht hj i p hp q hb hr
  simp only [good,Bool.and_eq_true] at h
  have low := floor_bound h.1.1 ht h.1.2 hj i p hp
  rw [← hb] at low
  let d := denX 0 * denY (j+1)
  let m := (j+1+1)*(j+1+1)
  have hd : 0 < d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hD : coarseDen 0 (j+1) = m * d := by
    simp only [coarseDen,Nat.zero_add,Nat.one_mul,m,d,Nat.mul_assoc]
  have hs : slot w.low (39*j+i.val) ≤ d * freeAt w.g (rate w.g (lane i) p) q.1 0 (j+1) :=
    low.trans ((Finset.le_sup (mem_univ w.witness)).trans ((ceiling_le hd).mp le_rfl))
  simp only [saving, ← Nat.mul_assoc]
  exact arithmetic hd hm hh hs hD (marked_le_freeAt _ _ _ _ _)
end
end Vertical27
#print axioms Vertical27.deduct
