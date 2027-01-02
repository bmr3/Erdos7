import Mask26
import Word26

namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns primary

theorem range_load0 (b : Fin 2) (z : Grid) (q : Quad) :
    load0 b z q ≥ 1 ∧ load0 b z q ≤ 5 := by
  simp only [load0]
  split_ifs <;> decide

theorem mix_spec (b : Fin 2) (z : Grid) (f : ℕ → ℕ) (hf : ∀ n, 1 ≤ n → n ≤ 5 → f n ≤ K) :
    Fits (mix (mask b z) f) K ∧
      ∀ i < 280, digit (mix (mask b z) f) i = f (load0 b z (decodeQ16 i)) := by
  let m := mask b z
  have hm (j : ℕ) (hj : j < 280) := valid_mask b z j hj
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at hm
  have lim1 (k n : ℕ) : flag k n ≤ 1 := by unfold flag; split <;> decide
  have f0 : Fits m.a 1 := fun j hj => (hm j hj).1.1.1.1.le.trans (lim1 _ _)
  have f1 : Fits m.b 1 := fun j hj => (hm j hj).1.1.1.2.le.trans (lim1 _ _)
  have f2 : Fits m.c 1 := fun j hj => (hm j hj).1.1.2.le.trans (lim1 _ _)
  have f3 : Fits m.d 1 := fun j hj => (hm j hj).1.2.le.trans (lim1 _ _)
  have f4 : Fits m.e 1 := fun j hj => (hm j hj).2.le.trans (lim1 _ _)
  obtain ⟨a,ha⟩ := fits_mul f0 (hf 1 (by decide) (by decide)) (by decide)
  obtain ⟨c,hc⟩ := fits_mul f1 (hf 2 (by decide) (by decide)) (by decide)
  obtain ⟨d,hd⟩ := fits_mul f2 (hf 3 (by decide) (by decide)) (by decide)
  obtain ⟨e,he⟩ := fits_mul f3 (hf 4 (by decide) (by decide)) (by decide)
  obtain ⟨u,hu⟩ := fits_mul f4 (hf 5 (by decide) (by decide)) (by decide)
  obtain ⟨ac,hac⟩ := fits_add a c (by decide)
  obtain ⟨acd,hacd⟩ := fits_add ac d (by decide)
  obtain ⟨acde,hacde⟩ := fits_add acd e (by decide)
  obtain ⟨_,hs⟩ := fits_add acde u (by decide)
  have hx (i : ℕ) (hi : i < 280) :
      digit (mix (mask b z) f) i = f (load0 b z (decodeQ16 i)) := by
    unfold mix
    rw [hs i hi,hacde i hi,hacd i hi,hac i hi,ha i hi,hc i hi,hd i hi,he i hi,hu i hi]
    obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := hm i hi
    dsimp only [m]
    rw [h0,h1,h2,h3,h4]
    have hn := range_load0 b z (decodeQ16 i)
    generalize load0 b z (decodeQ16 i) = n at *
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      simp [flag]
  exact ⟨fun j hj => (hx j hj).le.trans (hf _ (range_load0 ..).1 (range_load0 ..).2),hx⟩

theorem below_spec {f : ℕ → ℕ} (h : below f = true) : ∀ n, 1 ≤ n → n ≤ 6 → f n ≤ K := by
  intro n hn hn'
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto

theorem info_spec {e : Entry} {z : Grid} (h : (info e z).1 = true) :
    (Fits (info e z).2.1 K ∧ Fits (info e z).2.2 K) ∧
    ∀ q : Quad,
      let x := base (frame16 (e.g/560)) q.1 0 0 q.2 z
      let f := primary e.tag e.g e.key 0 0 z
      digit (info e z).2.1 (quadIndex q) = f x ∧
      digit (info e z).2.2 (quadIndex q) = f (x+1) := by
  let f := primary e.tag e.g e.key 0 0 z
  let b := (frame16 (e.g/560)).b
  have h₀ : below f = true := h
  have hx := below_spec h₀
  obtain ⟨a,c⟩ := mix_spec b z f (fun n h1 h2 => hx n h1 (by omega))
  obtain ⟨d,t⟩ := mix_spec b z (fun n => f (n+1)) (fun n _ h2 => hx (n+1) (by omega) (by omega))
  refine ⟨⟨a,d⟩,?_⟩
  intro q
  have h₁ := c _ (quadIndex_lt q)
  have h₂ := t _ (quadIndex_lt q)
  rw [decode_index] at h₁ h₂
  exact ⟨h₁,h₂⟩

end
end CommonCorner26
#print axioms CommonCorner26.info_spec
