import SpatialProof27
import SpatialRows27
namespace Spatial27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open OddCoverSymmetry25
set_option maxRecDepth 50000
set_option maxHeartbeats 2600000
set_option Elab.async false

def capped (e : Entry) (T : Curve) (v d : ℕ) :=
  let xs := cells (cache T) e v
  (List.range 280).all fun k => under xs (decodeQ16 k) d

def mids (e : Entry) (v : ℕ) : List (Fin 39) → List ℕ → Bool
  | [],[] => true
  | i::is,w::ws => capped e (continuation (tag i) e) v (slot (clean w) v) && mids e v is ws
  | _,_ => false

def checkAt (omitLow : Bool) (e : Entry) (r : Certificate) (v : ℕ) :=
  let short := Later27.uniform e
  let I := List.finRange 39
  match r.parts.take 40 with
  | [] => false
  | w::ws =>
    (omitLow || under (cells (cache (first false e)) e v) (decodeQ16 e.xi7) (slot (clean w) v)) &&
    (if short then mids e v (I.eraseIdx 33) (ws.eraseIdx 33) else mids e v I ws) &&
    capped e (first true e) v (high r v)

noncomputable section
attribute [local irreducible] continuation first tag capped
def LowAt (e : Entry) (r : Certificate) (v : ℕ) :=
  rates (560*e.shape) (site e v).low e.xi7 ≤ slot (clean ((r.parts[0]?).getD 0)) v

theorem capped_ok {e : Entry} {T : Curve} {v d : ℕ}
    (h : capped e T v d = true) :
    ∀ k < 280, rates (560*e.shape) (weigh e v T) k ≤ d := by
  unfold capped at h
  intro k hk
  exact correct e T v (decodeQ16 k) (List.all_eq_true.mp h k (List.mem_range.mpr hk))

theorem mids_ok {e : Entry} {v : ℕ} {I : List (Fin 39)} {W : List ℕ}
    (h : mids e v I W = true) :
    covers v (I.map fun i => rates (560*e.shape) (weigh e v (continuation (tag i) e))) W := by
  induction I generalizing W with
  | nil =>
    cases W with
    | nil => exact True.intro
    | cons w ws => simp only [mids,Bool.false_eq_true] at h
  | cons i is ih =>
    cases W with
    | nil => simp only [mids,Bool.false_eq_true] at h
    | cons w ws =>
      rw [mids,Bool.and_eq_true] at h
      rw [List.map_cons,covers]
      exact ⟨capped_ok (T:=continuation (tag i) e) (e:=e) (v:=v) (d:=slot (clean w) v) h.1,ih h.2⟩

lemma first_word {xs : List ℕ} {w : ℕ} {ws : List ℕ}
    (h : xs.take 40 = w::ws) : (xs[0]?).getD 0 = w := by
  cases xs with
  | nil => contradiction
  | cons x xs => simp at h; exact h.1

theorem sound (skipLow : Bool) (e : Entry) (r : Certificate) (v : ℕ)
    (hl : skipLow = true → LowAt e r v)
    (h : checkAt skipLow e r v = true) : Later27.mainNeed r e v := by
  unfold checkAt at h
  dsimp only at h
  cases hw : r.parts.take 40 with
  | nil => simp [hw] at h
  | cons w ws =>
    simp only [hw,Bool.and_eq_true,Bool.or_eq_true] at h
    have hh : peak (560*e.shape) (site e v).highT ≤ high r v := by
      rw [← worst_rates]
      exact (worst_le _ _).mpr (capped_ok (T:=first true e) (e:=e) (v:=v) (d:=high r v) h.2)
    have low : rates (560*e.shape) (site e v).low e.xi7 ≤ slot (clean w) v := by
      rcases h.1.1 with ho|hc
      · specialize hl ho
        unfold LowAt at hl
        rwa [first_word hw] at hl
      · exact correct e (first false e) v (decodeQ16 e.xi7) hc
    have hm := h.1.2
    unfold Later27.mainNeed
    split
    · next hu =>
      rw [if_pos hu] at hm
      unfold Remaining body
      simp only [site]
      rw [hw,List.eraseIdx_cons_succ,List.eraseIdx_cons_succ,List.eraseIdx_map]
      exact ⟨⟨fun _ _ => low,mids_ok (e:=e) (v:=v) hm⟩,hh⟩
    · next hu =>
      rw [if_neg hu] at hm
      unfold Spatial body
      simp only [site]
      rw [hw]
      exact ⟨⟨fun _ _ => low,mids_ok (e:=e) (v:=v) hm⟩,hh⟩
end
end Spatial27
#print axioms Spatial27.sound
