import Scalar14

/-! Extend the packed 5 × 28 reserve calculation to both observed marks.
The packed identity implies the original scalar Boolean check. -/
namespace OddCoverReserve
open OddCoverTerminal OddCoverWords
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def markX (e : Entry) (s r : Nat) :=
  (if r == e.first/28 then 4 else 6) - (if e.h == s then 2 else 0)

def markY (e : Entry) (s c t : Nat) :=
  baseY c t e.first - (if e.l == s then 4 else 0)

def markedFactor (e : Entry) (s : Nat) :=
  let a := cell e.shape s
  hcode a.1 (markX e s a.1) * vcode a.2.1 a.2.2 (markY e s a.2.1 a.2.2)

def markedMass (e : Entry) : Nat → Nat
  | 0 => 0
  | s+1 => markedMass e s + markedFactor e s * e.weight s

lemma hor2 : scan (fun r => horCheck r 2) 5 = true := by decide +kernel
lemma ver8 : scan (fun c => scan (fun t => verCheck c t 8) 7) 4 = true := by decide +kernel

attribute [local irreducible] pack

lemma hmark (e : Entry) (s r : Nat) (hr : r < 5) :
    hcode r (markX e s r) = pack (B^28) 5 (horizontal r (markX e s r)) := by
  have h := scanned hor_check _ hr
  have k := scanned hor2 _ hr
  simp only [horCheck,Bool.and_eq_true,beq_iff_eq] at h k
  unfold markX
  split_ifs <;> first | exact k | exact h.1 | exact h.2

lemma vmark (e : Entry) (s c t : Nat) (hc : c < 4) (ht : t < 7) :
    vcode c t (markY e s c t) = pack B 28 (vertical c t (markY e s c t)) := by
  have h := scanned (scanned ver_check _ hc) _ ht
  have k := scanned (scanned ver8 _ hc) _ ht
  simp only [verCheck,Bool.and_eq_true,beq_iff_eq] at h k
  unfold markY baseY
  split_ifs <;> first | exact k | exact h.1.1 | exact h.1.2 | exact h.2

lemma area_mark (e : Entry) (s v : Nat) :
    let a := cell e.shape s
    horizontal a.1 (markX e s a.1) (v/28) *
      vertical a.2.1 a.2.2 (markY e s a.2.1 a.2.2) (v%28) =
        (6-x e v s) * (20-y e v s) := by
  dsimp only
  unfold horizontal vertical markX markY baseY x y
  dsimp only
  rw [show v%28/7 = v/7%4 by omega, show (v%28)%7=v%7 by omega]
  apply congrArg₂ Nat.mul
  · split_ifs <;> omega
  · omega

lemma markedFactor_eq {e : Entry} (hc : e.shape < 6) (s : Nat) (hs : s < size e.shape) :
    markedFactor e s = pack B 140 (fun v => (6-x e v s)*(20-y e v s)) := by
  obtain ⟨hr,hd,ht,_⟩ := indices ⟨e.shape,hc⟩ ⟨s,hs⟩
  unfold markedFactor
  dsimp only
  rw [hmark _ _ _ hr,vmark _ _ _ _ hd ht,pack_tensor]
  exact pack_ext (fun v _ => area_mark e s v)

lemma markedMass_eq {e : Entry} (hc : e.shape < 6) (s : Nat) (hs : s ≤ size e.shape) :
    markedMass e s = pack B 140 (fun v => mass e v s) := by
  induction s with
  | zero => simp only [markedMass,mass,pack_zero]
  | succ s ih =>
    rw [markedMass,ih (by omega),markedFactor_eq hc s hs,← pack_mul,← pack_add]
    rfl

lemma check_of_eq {e : Entry} {z n : Nat} (hn : n ≤ 140)
    (h : ∀ i < n, mass e (140-n+i) (size e.shape) = penalty e + funds (readAt i z)) :
    checkMass e n z = true := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [checkMass,Bool.and_eq_true,beq_iff_eq]
    constructor
    · simpa only [show 140-(n+1)+0 = 139-n by omega,readAt] using h 0 (by omega)
    · apply ih (by omega)
      intro i hi
      simpa only [show 140-(n+1)+(i+1) = 140-n+i by omega,readAt] using h (i+1) (by omega)

def markedBatch : List Entry → List Nat → Bool
  | [], [] => true
  | e::es,z::zs => decide (e.shape < 6) && checkWeights e (size e.shape) &&
    (markedMass e (size e.shape) == planeDigit z + penalty e * ones 1 140) &&
    markedBatch es zs
  | _,_ => false

theorem verify_of_marked {es : List Entry} {zs : List Nat} (h : markedBatch es zs = true) :
    verify es zs = true := by
  induction es generalizing zs with
  | nil => cases zs <;> simp_all [markedBatch,verify]
  | cons e es ih =>
    cases zs with
    | nil => simp [markedBatch] at h
    | cons z zs =>
      simp only [markedBatch,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨⟨hc,hw⟩,he⟩,ht⟩ := h
      simp only [verify,Bool.and_eq_true]
      refine ⟨⟨hw,check_of_eq le_rfl ?_⟩,ih ht⟩
      rw [markedMass_eq hc _ le_rfl,planeDigit_eq,Nat.mul_comm (penalty e),
        pack_const,← pack_add] at he
      have h1 (i : Nat) (_ : i < 140) : mass e i (size e.shape) < B := by
        have := mass_bound (weights_sound hw) _ le_rfl i
        have hs : size e.shape ≤ 17 := by unfold size; split <;> decide
        unfold B
        omega
      have h2 (i : Nat) (_ : i < 140) : funds (readAt i z) + penalty e < B := by
        unfold funds B penalty
        split_ifs <;> omega
      intro i hi
      rw [Nat.sub_self,Nat.zero_add,pack_inj _ _ _ h1 h2 he i hi,Nat.add_comm]

end OddCoverReserve
#print axioms OddCoverReserve.verify_of_marked
