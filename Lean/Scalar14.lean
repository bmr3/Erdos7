import Digits14

namespace OddCoverReserve
open OddCoverTerminal OddCoverWords
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def horizontal (r a i : Nat) := a - (if r == i then 1 else 0)
def vertical (c t b j : Nat) := b - (if c == j/7 then 1 else 0) - (if t == j%7 then 1 else 0)

def hcode (r a : Nat) := a * ones 28 5 - unit (28*r)
def vcode (c t b : Nat) := b * ones 1 28 - ones 1 7 * unit (7*c) - ones 7 4 * unit t

def horCheck (r a : Nat) := hcode r a == pack (B^28) 5 (horizontal r a)
def verCheck (c t b : Nat) := vcode c t b == pack B 28 (vertical c t b)

lemma hor_check : scan (fun r => horCheck r 4 && horCheck r 6) 5 = true := by decide +kernel

lemma ver_check :
    scan (fun c => scan (fun t => verCheck c t 12 && verCheck c t 16 && verCheck c t 20) 7)
      4 = true := by decide +kernel

attribute [local irreducible] pack

lemma hor_poly (r f : Nat) (hr : r < 5) :
    hcode r (if r == f/28 then 4 else 6) =
      pack (B^28) 5 (horizontal r (if r == f/28 then 4 else 6)) := by
  have h := scanned hor_check _ hr
  simp only [horCheck,Bool.and_eq_true,beq_iff_eq] at h
  split
  · exact h.1
  · exact h.2

def baseY (c t f : Nat) := 20 - (if c == (f/7)%4 then 4 else 0) - (if t == f%7 then 4 else 0)

lemma ver_poly (c t f : Nat) (hc : c < 4) (ht : t < 7) :
    vcode c t (baseY c t f) = pack B 28 (vertical c t (baseY c t f)) := by
  have h := scanned (scanned ver_check _ hc) _ ht
  simp only [verCheck,Bool.and_eq_true,beq_iff_eq] at h
  unfold baseY
  split_ifs <;> first | exact h.1.1 | exact h.1.2 | exact h.2

lemma area_eq {e : Entry} {s : Nat} (hh : e.h = 17) (hl : e.l = 17)
    (hs : s < size e.shape) (v : Nat) :
    let a := cell e.shape s
    horizontal a.1 (if a.1 == e.first/28 then 4 else 6) (v/28) *
      vertical a.2.1 a.2.2 (baseY a.2.1 a.2.2 e.first) (v%28) =
        (6-x e v s) * (20-y e v s) := by
  have hu : s < 17 := by unfold size at hs; split at hs <;> omega
  dsimp only
  unfold horizontal vertical baseY x y
  simp only [hh,hl,show (17 == s) = false by simp;omega, Bool.false_eq_true,if_false,
    show v%28/7 = v/7%4 by omega, show (v%28)%7=v%7 by omega]
  apply congrArg₂ Nat.mul
  · split_ifs <;> omega
  · omega

lemma factor_eq {e : Entry} (hc : e.shape < 6) (hh : e.h = 17) (hl : e.l = 17)
    (s : Nat) (hs : s < size e.shape) :
    factor e s = pack B 140 (fun v => (6-x e v s)*(20-y e v s)) := by
  let a := cell e.shape s
  obtain ⟨hr,hd,ht,_⟩ := indices ⟨e.shape,hc⟩ ⟨s,hs⟩
  change hcode a.1 (if a.1 == e.first/28 then 4 else 6) *
    vcode a.2.1 a.2.2 (baseY a.2.1 a.2.2 e.first) = _
  rw [hor_poly _ _ hr, ver_poly _ _ _ hd ht, pack_tensor]
  exact pack_ext (fun v _ => area_eq hh hl hs v)

lemma mass_eq {e : Entry} (hc : e.shape < 6) (hh : e.h = 17) (hl : e.l = 17)
    (s : Nat) (hs : s ≤ size e.shape) :
    packedMass e s = pack B 140 (fun v => mass e v s) := by
  induction s with
  | zero =>
    simp only [packedMass,mass,pack_zero]
  | succ s ih =>
    rw [packedMass, ih (by omega), factor_eq hc hh hl s hs, ← pack_mul, ← pack_add]
    rfl

lemma mass_bound {e : Entry} (hw : ∀ s, s < size e.shape → e.weight s ≤ 1000)
    (s : Nat) (hs : s ≤ size e.shape) (v : Nat) : mass e v s ≤ s * 120000 := by
  induction s with
  | zero => simp [mass]
  | succ s ih =>
    rw [mass,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.sub_le 6 _) (Nat.sub_le 20 _)) (hw s hs))

theorem unpack {e : Entry} {z : Nat} (hc : e.shape < 6) (hh : e.h = 17) (hl : e.l = 17)
    (hw : ∀ s, s < size e.shape → e.weight s ≤ 1000)
    (he : packedMass e (size e.shape) = planeDigit z + 105000 * ones 1 140) : Valid e z := by
  rw [mass_eq hc hh hl _ le_rfl, planeDigit_eq, Nat.mul_comm 105000, pack_const, ← pack_add] at he
  have h1 (i : Nat) (_ : i < 140) : mass e i (size e.shape) < B := by
    have h := mass_bound hw _ le_rfl i
    have hs : size e.shape ≤ 17 := by unfold size; split <;> decide
    unfold B
    omega
  have h2 (i : Nat) (_ : i < 140) : funds (readAt i z) + 105000 < B := by
    unfold funds B
    omega
  refine ⟨hw,fun v => ?_⟩
  rw [pack_inj _ _ _ h1 h2 he v.val v.isLt, Nat.add_comm]
  simp only [penalty, hh, beq_self_eq_true,if_true]

end OddCoverReserve
#print axioms OddCoverReserve.unpack
