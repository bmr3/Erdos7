import CompactRate15

/-! The same upper tariff written solely in terms of a seven-coordinate
cofactor. It can be evaluated without knowing the table or its dimension. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverTriple OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
variable {n : ℕ} {d : Table n} {K : Finset (Fin n)}

structure Digit where
  p : ℕ
  c : ℝ
  e : ℕ

def digit (i : Fin n) (q : Axis (Fin n)) : Digit := ⟨q.p,q.c,q.d i⟩

def tailDigits (v : Tail7) : List Digit :=
  [⟨11,5/3,v 1⟩, ⟨13,3/2,v 2⟩, ⟨17,8/5,v 3⟩, ⟨19,9/5,v 4⟩, ⟨23,11/5,v 5⟩, ⟨29,7/3,v 6⟩]

def paid (q : Digit) (qs : List Digit) (m s : ℕ) (f : ℕ → ℝ) : ℝ :=
  if 0 < q.e ∧ ¬ ∃ r ∈ qs, 0 < r.e then
    geom q.p (q.e-1) * blend (threshold q.p) m s f / denom q.p (threshold q.p)
  else 0

def charge : List Digit → ℕ → ℕ → Tariff
  | [], _, _, _ => 0
  | q::qs, m, s, f => paid q qs m s f +
      collapse q.p q.c q.e m (fun a => charge qs a (s+q.e) f)

def tailLater (v : Tail7) (k : Fin 3) (x y : ℝ) (f : ℕ → ℝ) :=
  firstCollapse 7 (cap7 (knob k)) (gamma7 (knob k) x y) (v 0)
    (fun a => charge (tailDigits v) a (v 0) f)

def tailAfter (v : Tail7) (W : Rule) (z : Grid) (f : ℕ → ℝ) :=
  ∑ k, mix W z k * tailLater v k (W.x z).val (W.y z).val f

lemma compactFuture_eq (i : Fin n) (qs : List (Axis (Fin n))) (m s : ℕ) (f : ℕ → ℝ) :
    compactFuture i qs m s f = charge (qs.map (digit i)) m s f := by
  induction qs generalizing m s with
  | nil => simp [compactFuture,charge]
  | cons q qs ih =>
    have he : (∃ r ∈ qs.map (digit i), 0 < r.e) ↔ active qs i := by
      constructor
      · rintro ⟨r,hr,hp⟩
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hr
        exact ⟨p,hp',hp⟩
      · rintro ⟨p,hp,h⟩
        exact ⟨digit i p,List.mem_map_of_mem hp,h⟩
    rw [compactFuture,List.map_cons,charge]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [instantScalar,paid,he,endpoints,mem_filter,mem_univ,true_and,digit]
    · simp only [ih,digit]

lemma compactLater_eq_tail (d : Table n) (i : Fin n) (k : Fin 3) (x y : ℝ) (f : ℕ → ℝ) :
    compactLater d i k x y f = tailLater (tail7 d i) k x y f := by
  simp only [compactLater,compactFuture_eq]
  rfl

lemma compactAfter_eq_tail (d : Table n) (W : Rule) (i : Fin n) (z : Grid) (f : ℕ → ℝ) :
    compactAfter d W i z f = tailAfter (tail7 d i) W z f := by
  simp only [compactAfter,compactLater_eq_tail,tailAfter]

def singletonTable (v : Tail7) : Table 1 :=
  fun _ => ![0,0,v 0,v 1,v 2,v 3,v 4,v 5,v 6]

lemma singleton_tail (v : Tail7) : tail7 (singletonTable v) 0 = v := by
  funext i
  fin_cases i <;> rfl

theorem tailAfter_pos (v : Tail7) (W : Rule) (z : Grid) : Positive (tailAfter v W z) := by
  have h := compactAfter_pos (singletonTable v) W 0 z
  have he : compactAfter (singletonTable v) W 0 z = tailAfter v W z := by
    funext f
    rw [compactAfter_eq_tail,singleton_tail]
  exact he ▸ h

theorem rate_le_tail (hk : Reps d K) (W : Rule) (z : Grid) (w : Fin n → ℝ) :
    W.rate z d w ≤
    (∑ e ∈ range (height7 d), before W e z
      (ramp (completed7 d w (W.x z).val (W.y z).val e))) +
    ∑ i ∈ K, tailAfter (tail7 d i) W z (ramp (groupCount d w i)) := by
  simpa only [compactAfter_eq_tail] using rate_le hk W z w

end
end OddCoverSlots
#print axioms OddCoverSlots.rate_le_tail
#print axioms OddCoverSlots.tailAfter_pos
