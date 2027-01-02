import Routes27
namespace Later27
open OddCoverShape OddCoverTotals25 OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

def code (w : ℕ) (b : Row) : ℕ := (w >>> (3*b.val)) % 8
def source (w : ℕ) (b : Row) : Row :=
  ⟨(code w b - 1)%5,Nat.mod_lt _ (by decide)⟩
def stepOK (e : Entry) (r : Certificate) (w : ℕ) :=
  (List.finRange 5).all fun b => code w b == 0 || valid e r (source w b) b

def checked : List Entry → List Certificate → List ℕ → Bool
  | [],[],[] => true
  | e::es,r::rs,w::ws => stepOK e r w && checked es rs ws
  | _,_,_ => false
def removed (w : ℕ) := (List.finRange 5).countP fun b => code w b != 0

theorem removed_safe {e : Entry} {r : Certificate} {w : ℕ}
    (h : stepOK e r w = true) (b : Row) (hc : code w b ≠ 0)
    (k : ℕ) (hk : k < 28) : ¬Keep e r (28*b.val+k) := by
  have hb := List.all_eq_true.mp h b (List.mem_finRange _)
  simp only [Bool.or_eq_true,beq_iff_eq] at hb
  exact fun hkeep => hkeep _ b k hk rfl (hb.resolve_left hc)

theorem at_step {es : List Entry} {rs : List Certificate} {ws : List ℕ}
    (h : checked es rs ws = true) (n : ℕ) {w : ℕ} (hw : ws[n]? = some w) :
    ∃ e r, es[n]? = some e ∧ rs[n]? = some r ∧ stepOK e r w = true := by
  induction n generalizing es rs ws with
  | zero =>
    cases es <;> cases rs <;> cases ws <;> simp_all [checked]
  | succ n ih =>
    cases es with
    | nil => cases rs <;> cases ws <;> simp_all [checked]
    | cons a es =>
      cases rs with
      | nil => contradiction
      | cons b rs =>
        cases ws with
        | nil => contradiction
        | cons d ws =>
          simp only [checked,Bool.and_eq_true] at h
          exact ih h.2 hw
end
end Later27
#print axioms Later27.removed_safe
#print axioms Later27.at_step
