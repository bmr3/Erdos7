import Swap27

namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] frame16 OddCoverTail26.index

def signature (e : Entry) (z : Grid) :=
  let k := index e.shape z
  (e.h == k, e.l == k, e.w k 0, e.w k 1, e.w k 2)

def sameWeights (e : Entry) (a b : Row) :=
  (List.finRange 4).all fun c => signature e (a,c) == signature e (b,c)

def fixed (e : Entry) (a b : Row) :=
  fixes a b (decodeV16 e.first).1 && fixes a b (decodeQ16 e.xi7).2.1 &&
    (!(e.extra < 280) || fixes a b (decodeQ16 e.extra).2.1)

def valid (e : Entry) (r : Certificate) (a b : Row) :=
  decide (a < b) && baseOK e.shape a b && fixed e a b &&
    sameWeights e a b && rowSlice r a b

theorem same_signature {e : Entry} {a b : Row} (h : sameWeights e a b = true) (z : Grid) :
    signature e (Equiv.swap a b z.1,z.2) = signature e z := by
  have he := eq_of_beq (List.all_eq_true.mp h z.2 (List.mem_finRange _))
  rcases z with ⟨i,c⟩
  by_cases ha : i = a
  · subst i;rw [Equiv.swap_apply_left];exact he.symm
  by_cases hb : i = b
  · subst i;rw [Equiv.swap_apply_right];exact he
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem same_bits {e : Entry} {a b : Row} (h : sameWeights e a b = true) (z : Grid) :
    (e.h = index e.shape (Equiv.swap a b z.1,z.2) ↔ e.h = index e.shape z) ∧
    (e.l = index e.shape (Equiv.swap a b z.1,z.2) ↔ e.l = index e.shape z) ∧
    ∀ k : Fin 3, e.w (index e.shape (Equiv.swap a b z.1,z.2)) k.val =
      e.w (index e.shape z) k.val := by
  have he := same_signature h z
  simp only [signature,Prod.mk.injEq] at he
  refine ⟨?_,?_,?_⟩
  · exact (beq_iff_eq.symm.trans (iff_of_eq (congrArg (· = true) he.1))).trans beq_iff_eq
  · exact (beq_iff_eq.symm.trans (iff_of_eq (congrArg (· = true) he.2.1))).trans beq_iff_eq
  intro k
  rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 by omega) with hk|hk|hk
  · rw [hk];exact he.2.2.1
  · rw [hk];exact he.2.2.2.1
  · rw [hk];exact he.2.2.2.2

theorem row_iff {a b r : Row} (h : fixes a b r = true) (i : Row) :
    r = Equiv.swap a b i ↔ r = i :=
  Iff.trans (by rw [swap_fixes h] : r = Equiv.swap a b i ↔
      Equiv.swap a b r = Equiv.swap a b i) (Equiv.apply_eq_iff_eq ..)

theorem score_fixed {s : ℕ} {a b : Row} (hb : baseOK s a b = true) {q : Quad}
    (h : fixes a b q.2.1 = true) (z : Grid) :
    q.score (frame16 s) (Equiv.swap a b z.1,z.2) = q.score (frame16 s) z := by
  simp only [Quad.score,Frame.block,swap_side hb,row_iff h]

theorem vertex (a : Row) (k : ℕ) (hk : k < 28) :
    decodeV16 (28*a.val+k) = (a,(decodeV16 k).2) := by
  simp only [decodeV16,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem swap_factor {e : Entry} {a b : Row} (hb : baseOK e.shape a b = true)
    (hf : fixed e a b = true) (hw : sameWeights e a b = true)
    {k : ℕ} (hk : k < 28) (u v : ℕ) (z : Grid) :
    factor e (28*b.val+k) u v (Equiv.swap a b z.1,z.2) =
      factor e (28*a.val+k) u v z := by
  have eq : b = Equiv.swap a b z.1 ↔ a = z.1 :=
    Iff.trans (by rw [Equiv.swap_apply_left] : b = Equiv.swap a b z.1 ↔
      Equiv.swap a b a = Equiv.swap a b z.1) (Equiv.apply_eq_iff_eq ..)
  simp only [fixed,Bool.and_eq_true] at hf
  have hh := hf.1.1
  obtain ⟨hx,hy,_⟩ := same_bits hw z
  simp only [factor,vertex _ _ hk,Frame.block,swap_side hb,row_iff hh,eq,hx,hy]

theorem first_fixed {e : Entry} {a b : Row} (hw : sameWeights e a b = true)
    (z : Grid) (t : Bool) (n : ℕ) :
    first t e (Equiv.swap a b z.1,z.2) n = first t e z n := by
  simp only [first,(same_bits hw z).2.2]

theorem rest_fixed {e : Entry} {a b : Row} (hb : baseOK e.shape a b = true)
    (hf : fixed e a b = true) (hw : sameWeights e a b = true)
    (z : Grid) (t n : ℕ) :
    continuation t e (Equiv.swap a b z.1,z.2) n = continuation t e z n := by
  simp only [fixed,Bool.and_eq_true,Bool.or_eq_true] at hf
  have h := score_fixed hb (q := decodeQ16 e.xi7) hf.1.2 z
  by_cases ha : e.extra < 280
  · have hh := score_fixed hb (q := decodeQ16 e.extra) (hf.2.resolve_left (by simp [ha])) z
    simp only [continuation,(same_bits hw z).2.2,h,hh]
  · simp only [continuation,(same_bits hw z).2.2,h,if_neg ha]
end
end Later27
#print axioms Later27.swap_factor
#print axioms Later27.rest_fixed
