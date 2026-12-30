import Ordinary14
namespace OddCoverReserve
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def tag (e : Entry) := (e.shape * 280 + e.xi7) * 140 + e.first
def exceptional (e : Entry) := e.shape == 2 && e.first == 47 &&
  (e.xi7 == 11 || e.xi7 == 151 || e.xi7 == 207)

def ordered (lo : Nat) : List Entry → Bool
  | [] => true
  | e::es => (!exceptional e && decide (lo ≤ tag e)) && ordered (tag e + 1) es

theorem ordered_sound {lo : Nat} {es : List Entry} (h : ordered lo es = true) :
    (∀ e ∈ es, exceptional e = false ∧ lo ≤ tag e) ∧
    es.Pairwise (fun e f => tag e < tag f) := by
  induction es generalizing lo with
  | nil => simp
  | cons e es ih =>
    simp only [ordered, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨hh, hp⟩ := ih h.2
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h.1
      · have hw := hh a ha
        exact ⟨hw.1,Nat.le_trans h.1.2 (Nat.le_of_lt hw.2)⟩
    · exact List.pairwise_cons.mpr ⟨fun f hf => (hh f hf).2,hp⟩

theorem keys_ordered : ordered 0 ordinary = true := by decide +kernel

theorem ordinary_unique : ordinary.Pairwise (fun e f => tag e < tag f) :=
  (ordered_sound keys_ordered).2

theorem ordinary_nonspecial (e : Entry) (he : e ∈ ordinary) : exceptional e = false :=
  ((ordered_sound keys_ordered).1 e he).1
end OddCoverReserve
#print axioms OddCoverReserve.ordinary_unique
#print axioms OddCoverReserve.ordinary_nonspecial
