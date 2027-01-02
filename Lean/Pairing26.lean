import LaterBills26
import Later26

/-! A linear check suffices for uniqueness of the ordinary source. -/
namespace Pairing26
open OddCoverShape OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 72000
set_option Elab.async false

def asc : ℕ → List Entry → Bool
  | _,[] => true
  | k,e::es => decide (k ≤ driver false e) && asc (driver false e+1) es

def aligned : List OddCoverVectors.Entry → List Entry → Bool
  | [], [] => true
  | a::as,e::es => (a.info.key == driver false e) && aligned as es
  | _,_ => false

theorem orderMain : asc 0 OddCoverTail26.ordinary = true := by decide +kernel
theorem keysMain : aligned OddCoverVectors.vectorMain OddCoverTail26.ordinary = true := by decide +kernel
theorem allMiddle :
    rowsMiddle.all (fun r => linked false (midEntry r.key) r) = true := by decide +kernel

lemma lower {k : ℕ} {es : List Entry} (h : asc k es = true) {e : Entry} (he : e ∈ es) :
    k ≤ driver false e := by
  induction es generalizing k with
  | nil => contradiction
  | cons a t ih =>
    simp only [asc,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with rfl|ht
    · exact h.1
    · exact h.1.trans (Nat.le_of_succ_le (ih h.2 ht))

lemma unique {k : ℕ} {es : List Entry} (h : asc k es = true) {e f : Entry}
    (he : e ∈ es) (hf : f ∈ es) (eq : driver false e = driver false f) : e = f := by
  induction es generalizing k with
  | nil => contradiction
  | cons a t ih =>
    simp only [asc,Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl|ht <;> rcases List.mem_cons.mp hf with rfl|hs
    · rfl
    · have := lower h.2 hs; omega
    · have := lower h.2 ht; omega
    · exact ih h.2 ht hs

theorem ordered {as : List OddCoverVectors.Entry} {es : List Entry}
    (h : aligned as es = true) {a : OddCoverVectors.Entry} {e : Entry}
    (hp : (a,e) ∈ as.zip es) :
    a ∈ as ∧ e ∈ es ∧ a.info.key = driver false e := by
  induction as generalizing es with
  | nil => simp at hp
  | cons x xs ih =>
    cases es with
    | nil => simp at hp
    | cons y ys =>
      simp only [aligned,Bool.and_eq_true,beq_iff_eq] at h
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with he|hm
      · cases he
        exact ⟨List.mem_cons_self,List.mem_cons_self,h.1⟩
      · obtain ⟨ha,he,hz⟩ := ih h.2 hm
        exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ he,hz⟩
end
end Pairing26
#print axioms Pairing26.orderMain
#print axioms Pairing26.keysMain
#print axioms Pairing26.allMiddle
