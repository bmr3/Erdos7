import Hard14
import Early14
/-! Scalar interpretation of the reserve fields of every row, including
the early ratios where the witness may vary between vertices. -/
namespace OddCoverReserve
open OddCoverWords OddCoverTerminal OddCoverAudit
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def legal (e : Entry) := decide (e.shape < 6 ∧ e.first < 140 ∧
  (e.h < size e.shape ∨ e.h = 17) ∧ (e.l < size e.shape ∨ e.l = 17))

lemma proj_legal : ProjectionReserve13.entries.all legal = true := by decide +kernel
lemma term_legal : TerminalReserve13.entries.all legal = true := by decide +kernel

def ReserveAt (z : Nat) (v : Fin 140) :=
  ∃ (e : Entry) (a : Nat), legal e = true ∧ (a = 1 ∨ a = 75) ∧
    (∀ s, s < size e.shape → e.weight s ≤ 1000) ∧
    a * mass e v.val (size e.shape) = a * penalty e + funds (readAt v.val z)

lemma from_valid {e : Entry} {z : Nat} (h : Valid e z) (hl : legal e = true) (v : Fin 140) : ReserveAt z v :=
  ⟨e,1,hl,Or.inl rfl,h.1,by simpa only [one_mul] using h.2 v⟩

lemma from_mem {es : List Entry} {zs : List Nat} {z : Nat}
    (h : verify es zs = true) (hl : es.all legal = true) (hz : z ∈ zs) (v : Fin 140) : ReserveAt z v := by
  induction es generalizing zs with
  | nil => cases zs <;> simp_all [verify]
  | cons e es ih =>
    cases zs with
    | nil => simp at hz
    | cons y ys =>
      simp only [verify,Bool.and_eq_true] at h
      simp only [List.all_cons,Bool.and_eq_true] at hl
      rcases List.mem_cons.mp hz with rfl|hz
      · refine from_valid (e:=e) ?_ hl.1 v
        refine ⟨weights_sound h.1.1, fun i => ?_⟩
        simpa only [Nat.sub_self,Nat.zero_add] using mass_sound h.1.2 (Nat.le_refl 140) i.isLt
      · exact ih h.2 hl.2 hz

def inverseFirst (n : Nat) := [4,3,2,5,0,1][n/2]?.getD 6

theorem inverse_ok :
    scan (fun n => decide (inverseFirst n < 6) &&
      (firstSlot (inverseFirst n) (n%2 == 1) == n)) 12 = true := by decide +kernel

lemma early_mem {z : Nat} (hz : z ∈ EarlyRows12.data) (v : Fin 140) : ReserveAt z v := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hz
  have hu : j < 12 := by rw [← EarlyRows12.size]; exact List.getElem?_eq_some_iff.mp hj |>.choose
  have h := scanned inverse_ok _ hu
  simp only [Bool.and_eq_true, decide_eq_true_eq,beq_iff_eq] at h
  let c : Fin 6 := ⟨inverseFirst j,h.1⟩
  let m := j%2 == 1
  obtain ⟨b,hb,_,h0⟩ := early_assignment c m
  rw [show firstSlot c.val m = j from h.2,hj] at hb
  cases Option.some.inj hb
  refine ⟨firstEntry c.val (firstAt c.val m v.val),scale m,?_,?_,?_,(h0 v).2.2.1⟩
  · exact decide_eq_true ⟨c.isLt,(h0 v).1,.inr rfl,.inr rfl⟩
  · unfold scale; split <;> simp
  · intro s hs
    exact le_of_eq (first_weight _ _ _ hs)

theorem ordinary_len : rowsOrd.length = 1900 := by
  simp only [rowsOrd,List.length_append, Ordinary0Rows12.size,Ordinary1Rows12.size,
    Ordinary2Rows12.size,Ordinary3Rows12.size,Ordinary4Rows12.size]

attribute [local irreducible] ordinary rowsOrd

lemma ordinary_mem {z : Nat} (hz : z ∈ rowsOrd) (v : Fin 140) : ReserveAt z v := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hz
  have hu : j < 1900 := by rw [← ordinary_len]; exact List.getElem?_eq_some_iff.mp hj |>.choose
  obtain ⟨e,b,_,hb,_,hc,_,hf,hh,hl,_,hv,_⟩ := ordinary_assignment ⟨j,hu⟩
  change rowsOrd[j]? = some b at hb
  rw [hj] at hb
  cases Option.some.inj hb
  exact from_valid hv (decide_eq_true ⟨hc,hf,.inr hh,.inr hl⟩) v

lemma total_rows :
    rows = (EarlyRows12.data ++ ProjectionRows12.data ++ TerminalRows12.data) ++ rowsOrd := by
  simp only [rows,rowsOrd,List.append_assoc]

theorem all_reserves {z : Nat} (hz : z ∈ rows) (v : Fin 140) :
    ReserveAt z v ∧
    120000 * bill (readAt v.val z) < 1000000000 * funds (readAt v.val z) := by
  refine ⟨?_,strict hz v⟩
  rw [total_rows] at hz
  simp only [List.mem_append] at hz
  rcases hz with ((hz|hz)|hz)|hz
  · exact early_mem hz v
  · exact from_mem ProjectionReserve13.correct proj_legal hz v
  · exact from_mem TerminalReserve13.correct term_legal hz v
  · exact ordinary_mem hz v
end OddCoverReserve
#print axioms OddCoverReserve.all_reserves
