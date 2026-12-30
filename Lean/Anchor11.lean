import Bridge11
import Spatial11

namespace OddCoverLive
open Finset OddCoverBridge
open scoped Classical
noncomputable section

structure Config where
  c : Fin 9 → ℝ
  pad : Fin 9 → ℝ
  hc : ∀ j, 0 ≤ c j
  hc' : ∀ j, c j ≤ minimal j
  hpad : ∀ j, 0 ≤ pad j

variable {L : ℕ}
abbrev Table (L : ℕ) := Fin L → Fin 9 → ℕ

def axis (d t : Table L) (C : Config) (j : Fin 9) : Axis (Fin L) where
  p := minimal j
  H := max 1 (univ.sup (fun k => d k j))
  d := fun k => d k j
  r := fun k => t k j % (minimal j ^ d k j)
  c := C.c j
  pad := C.pad j
  hp := (by decide +kernel : ∀ i, 1 < minimal i) j
  hd := fun k => le_max_of_le_right (le_sup (f := fun k => d k j) (mem_univ k))
  hc := C.hc j
  hc' := C.hc' j
  hpad := C.hpad j

def after11 (d t : Table L) (C : Config) : List (Axis (Fin L)) :=
  [axis d t C 4,axis d t C 5,axis d t C 6,axis d t C 7,axis d t C 8]

def after5 (d t : Table L) (C : Config) : List (Axis (Fin L)) :=
  axis d t C 2 :: axis d t C 3 :: after11 d t C

def Anchor (d t : Table L) (u v : ℕ) (k : Fin L) : Prop :=
  u ≡ t k 0 [MOD 3^d k 0] ∧ v ≡ t k 1 [MOD 5^d k 1]

def free (d t : Table L) (u v : ℕ) : Prop :=
  ∀ k, Anchor d t u v k → ∃ i : Fin 9, 2 ≤ i.val ∧ 0 < d k i

def weights (d t : Table L) (u v : ℕ) (k : Fin L) : ℝ :=
  if Anchor d t u v k then 1 else 0

lemma weights_nn (d t : Table L) (u v : ℕ) (k : Fin L) : 0 ≤ weights d t u v k := by
  unfold weights
  split <;> norm_num

def AllWords (d t : Table L) : Prop :=
  ∀ x : Fin 9 → ℕ, ∃ k, ∀ j, x j ≡ t k j [MOD minimal j ^ d k j]

lemma active_tail (d t : Table L) (C : Config) (k : Fin L)
    (h : ∃ i : Fin 9, 2 ≤ i.val ∧ 0 < d k i) :
    active (after5 d t C) k := by
  obtain ⟨i, hi, hd⟩ := h
  refine ⟨axis d t C i, ?_, hd⟩
  have he : i ∈ [2,3,4,5,6,7,8] := by revert hi; fin_cases i <;> decide
  change axis d t C i ∈ List.map (axis d t C) [2,3,4,5,6,7,8]
  exact List.mem_map_of_mem he

lemma anchor_cover {d t : Table L} (h : AllWords d t) (C : Config)
    {u v : ℕ} (hf : free d t u v) :
    Covers univ (after5 d t C) (weights d t u v) := by
  intro x
  obtain ⟨k, hk⟩ := h ![u,v,x 0,x 1,x 2,x 3,x 4,x 5,x 6]
  have ha : Anchor d t u v k := ⟨hk 0,hk 1⟩
  refine ⟨k, mem_univ _, by simp [weights,ha], active_tail d t C k (hf k ha), ?_⟩
  exact ⟨hk 2,hk 3,hk 4,hk 5,hk 6,hk 7,hk 8,True.intro⟩

theorem anchor_necessary {d t : Table L} (h : AllWords d t) (C : Config)
    {u v : ℕ} (hf : free d t u v) :
    1 ≤ charge univ (after5 d t C) (weights d t u v) :=
  necessary (weights_nn d t u v) (anchor_cover h C hf)

section
variable {ι : Type*}

def Axis.eraseTarget (q : Axis ι) : Axis ι := {q with r := fun _ => 0}

lemma endpoints_erase (q : Axis ι) (qs : List (Axis ι)) (S : Finset ι) :
    endpoints q.eraseTarget (qs.map Axis.eraseTarget) S = endpoints q qs S := by
  ext i
  have h : active (qs.map Axis.eraseTarget) i ↔ active qs i := by
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact ⟨p,hp,h⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨r.eraseTarget,List.mem_map_of_mem hr,h⟩
  simp only [endpoints,mem_filter,h]
  rfl

lemma charge_erase (S : Finset ι) (qs : List (Axis ι)) (w : ι → ℝ) :
    charge S (qs.map Axis.eraseTarget) w = charge S qs w := by
  induction qs generalizing w with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, charge, endpoints_erase, ih]
    rfl

lemma first_erase (S : Finset ι) (q : Axis ι) (qs : List (Axis ι)) (w : ι → ℝ) (t : ℝ) :
    first S q.eraseTarget (qs.map Axis.eraseTarget) w t = first S q qs w t := by
  simp only [first,endpoints_erase,charge_erase]
  rfl

lemma two_erase (S : Finset ι) (p q : Axis ι) (qs : List (Axis ι)) (w : ι → ℝ) (b t : ℝ) :
    two S p.eraseTarget q.eraseTarget (qs.map Axis.eraseTarget) w b t =
      two S p q qs w b t := by
  have h : endpoints p.eraseTarget (q.eraseTarget :: qs.map Axis.eraseTarget) S =
      endpoints p (q::qs) S := endpoints_erase p (q::qs) S
  simp only [two,h,first_erase]
  rfl

def Axis.retained (q : Axis ι) (L : Finset ι) (w : ι → ℝ) :=
  max (q.c/q.p) (1 - q.loss L w)

def score (S : Finset ι) (p q : Axis ι) (qs : List (Axis ι)) (w : ι → ℝ) :=
  two S p q qs w (p.retained (endpoints p (q::qs) S) w)
      (q.retained (endpoints q qs S) (blind p w))

theorem score_live {S : Finset ι} {p q : Axis ι} {qs : List (Axis ι)}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : Covers S (p::q::qs) w) :
    1 ≤ score S p q qs w := by
  apply two_discounts hw hc (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
  intro z _
  apply le_trans _ (le_max_right _ _)
  apply sub_le_sub_left
  apply max_le_max _ le_rfl
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (blind_le p q _ hw z) q.hc)

lemma score_erase (S : Finset ι) (p q : Axis ι) (qs : List (Axis ι)) (w : ι → ℝ)
    (hp : ∀ i, p.d i = 0 → p.r i = 0) :
    score S p.eraseTarget q.eraseTarget (qs.map Axis.eraseTarget) w = score S p q qs w := by
  have h : endpoints p.eraseTarget (q.eraseTarget :: qs.map Axis.eraseTarget) S =
      endpoints p (q::qs) S := endpoints_erase p (q::qs) S
  have hb : blind p.eraseTarget w = blind p w := by
    funext i
    by_cases hi : p.d i = 0
    · simp [blind,Axis.eraseTarget,hi,hp i hi]
    · simp [blind,Axis.eraseTarget,hi]
  simp only [score,two_erase,h,endpoints_erase,hb]
  rfl

end

/-- Only the first two residue targets remain in the numerical inequality. -/
def price (d : Table L) (C : Config) (w : Fin L → ℝ) :=
  score univ (axis d 0 C 2).eraseTarget (axis d 0 C 3).eraseTarget
    ((after11 d 0 C).map Axis.eraseTarget) w

theorem anchor_price {d t : Table L} (h : AllWords d t) (C : Config)
    {u v : ℕ} (hf : free d t u v) :
    1 ≤ price d C (weights d t u v) := by
  have h0 : ∀ k, (axis d t C 2).d k = 0 → (axis d t C 2).r k = 0 := by
    intro k hk
    change d k 2 = 0 at hk
    simp [axis,hk,Nat.mod_one]
  change 1 ≤ score univ (axis d t C 2).eraseTarget (axis d t C 3).eraseTarget
    ((after11 d t C).map Axis.eraseTarget) (weights d t u v)
  rw [score_erase _ _ _ _ _ h0]
  exact score_live (weights_nn d t u v) (anchor_cover h C hf)

end
end OddCoverLive
#print axioms OddCoverLive.anchor_necessary
#print axioms OddCoverLive.anchor_price
