import MatrixRun20
import Paths19

/-! Interpret each successful bit as a valid sequence of row transfers.
A different sequence may be chosen for each row. The outer target
and the mixed projections do not depend on the layer. -/
namespace OddCoverBits20
open Finset OddCoverShape OddCoverRows19
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def here (M : Matrix) (f : Bool) (n : ℕ) : BRule :=
  fun r c j k => (M.lane f (branch r) c j (k != 0)).testBit n

lemma trace_path (M : Matrix) (f : Bool) (n : ℕ) (r : Row) (x y : St) (l : Path)
    (h : (run M f (branch r) x y l).testBit n = true) :
    checkPath (here M f n) r x y l = true := by
  induction l generalizing x with
  | nil =>
    rw [run] at h
    split at h
    · assumption
    · simp at h
  | cons a l ih =>
    obtain ⟨c,j⟩ := a
    rw [run] at h
    split at h
    · next he =>
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      rw [checkPath,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,decide_eq_true_eq]
      exact ⟨⟨⟨he.1,h.1⟩,he.2⟩,ih _ h.2⟩
    · simp at h

lemma trace_pass {F : Frame} {A : OddCoverRows19.Rule} {M : Matrix} {n : ℕ} {f : Bool}
    {s t : VertY} (hp : (pass M F.b f s t).testBit n = true)
    (hs : ∀ r c j k, here M f n r c j k = true → A r c j k) :
    Reaches F A s t := by
  have hr (r : Row) : ∃ l, checkPath (here M f n) r (marks19 F.b s r) (marks19 F.b t r) l = true := by
    unfold pass at hp
    dsimp only at hp
    split at hp
    · rw [Nat.testBit_and,Bool.and_eq_true] at hp
      have hx : (anyBit (options F.b (branch r) s t)
          (run M f (branch r) (load F.b (branch r) s) (load F.b (branch r) t))).testBit n = true := by
        rcases show branch r = 0 ∨ branch r = 1 by omega with h|h
        · rw [h]; exact hp.1
        · rw [h]; exact hp.2
      obtain ⟨l,_,hl⟩ := any_sound hx
      exact ⟨l,trace_path M f n r _ _ l hl⟩
    · simp at hp
  choose path hx using hr
  exact checkPaths_sound (moves:=path) hs (List.all_eq_true.mpr fun r _ => hx r)

def Route (b : Fin 2) (n : ℕ) (s t : VertY) : Prop :=
  let edge := fun f a z => (pass (book b) b f a z).testBit n = true
  edge false s t ∧ (∀ k, ∃ K, edge true (s.1,k) (t.1,K)) ∧
    (∀ c, ∃ C, edge true (c,s.2) (C,t.2))

theorem route20 (b : Fin 2) (n : ℕ) (s : VertY) (h : (book b).root.testBit n = true)
    (hh : ((book b).keep s).testBit n = false) :
    ∃ t, ((book b).keep t).testBit n = true ∧ Route b n s t := by
  have ht := contained_sound (List.all_eq_true.mp (targets20 b) s (in_axis s)) h
  rw [Nat.testBit_or,hh,Bool.false_or] at ht
  obtain ⟨t,_,he⟩ := any_sound ht
  simp only [Nat.testBit_and,Bool.and_eq_true] at he
  refine ⟨t,he.1.1.1,he.2,?_,?_⟩
  · intro k
    have hm := columns20 b
    simp only [checkColumns,List.all_eq_true,List.mem_finRange,true_implies] at hm
    obtain ⟨K,_,hk⟩ := any_sound (contained_sound (hm s.1 t.1 k) he.1.1.2)
    exact ⟨K,hk⟩
  · intro c
    have hm := blocks20 b
    simp only [checkBlocks,List.all_eq_true,List.mem_finRange,true_implies] at hm
    obtain ⟨C,_,hc⟩ := any_sound (contained_sound (hm s.2 t.2 c) he.1.2)
    exact ⟨C,hc⟩

end OddCoverBits20
#print axioms OddCoverBits20.trace_pass
#print axioms OddCoverBits20.route20
