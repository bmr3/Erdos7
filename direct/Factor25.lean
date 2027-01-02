import GridLink25

/- Denominators and numerators of Layer16, at stage zero.
   The deletion terms involving a cut vanish at this stage. -/
namespace OddDirect25
open OddCoverShape OddCoverGroups Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000
set_option Elab.async false

def denX : ℕ → ℕ
  | 0 => 6
  | 1 => 18
  | n+2 => 3^(n+3)

def denY : ℕ → ℕ
  | 0 => 20
  | n+1 => 5^(n+2)

def numX (x : ℕ) : ℕ → ℕ
  | 0 => 4-x
  | 1 => 4-3*(x-4)
  | _+2 => 2

def numY (y : ℕ) : ℕ → ℕ
  | 0 => 16-y
  | _+1 => 4

def x6 (l p : Places) (z : Grid) :=
  (if l.1 = z.1 then 2 else 0) + (if p.1 = z.1 then 1 else 0)

def y20 (F : Frame) (l p : Places) (z : Grid) :=
  (if l.2.1 = z.2 then 4 else 0) + (if l.2.2 = F.block z then 4 else 0) +
  (if p.2.1 = z.2 then 1 else 0) + (if p.2.2 = F.block z then 1 else 0)

def original (a : Instance) (u v : ℕ) : OddCoverInteger.Price := fun z n =>
  let l := decodeV16 a.lead
  let p := decodeV16 a.vtx
  (numX (x6 l p z) u * numY (y20 (frame16 a.shape) l p z) v) * tariff a (enc z) n

theorem den_eq (u v : Nat) : denX u * denY v = den u v := by
  rcases u with _|_|u <;> rcases v with _|v <;> rfl

theorem factors (a : Instance) (hs : a.shape < 6) (u v : Nat) (z : Grid)
    (hz : z ∈ (frame16 a.shape).active) (n : Nat) :
    original a u v z n = Pr a u v z n := by
  have hl := address hs hz a.lead
  have hp := address hs hz a.vtx
  let x := x6 (decodeV16 a.lead) (decodeV16 a.vtx) z
  let y := y20 (frame16 a.shape) (decodeV16 a.lead) (decodeV16 a.vtx) z
  have xb : x ≤ 3 := by unfold x x6; split_ifs <;> decide
  have xe : row a.vtx (enc z) + 2*row a.lead (enc z) = x := by
    rw [hp.1,hl.1]
    unfold x x6
    split_ifs <;> decide
  have ye : col a.shape a.vtx (enc z) + 4*col a.shape a.lead (enc z) = y := by
    rw [hp.2,hl.2]
    unfold y y20
    split_ifs <;> decide
  have xx : numX x u = (if u == 0 then 4-x else if u == 1 then 4 else 2) := by
    rcases u with _|_|u
    · rfl
    · simp only [numX,Nat.sub_eq_zero_of_le (Nat.le_trans xb (by decide : 3 ≤ 4))]
      rfl
    · rfl
  have yy : numY y v = (if v == 0 then 16-y else 4) := by
    rcases v with _|v <;> rfl
  unfold Pr weight
  rw [xe,ye]
  exact congrArg₂ (fun i j : Nat => (i * j) * tariff a (enc z) n) xx yy

theorem refined_ext {F : Frame} {P Q : OddCoverInteger.Price} {q : Quad}
    {u v : Nat} {y : Grid} (hy : y ∈ F.active)
    (h : ∀ z ∈ F.active, ∀ n, P z n = Q z n) :
    OddCoverInteger.refined F P q u v y = OddCoverInteger.refined F Q q u v y := by
  unfold OddCoverInteger.refined
  apply Finset.sup_congr rfl
  intro r _
  let x := OddCoverInteger.restLoad F q u v r
  have hv : OddCoverInteger.value F P x = OddCoverInteger.value F Q x :=
    Finset.sum_congr rfl fun z hz => h z hz _
  have hj : ∀ z ∈ F.active, ∀ d, OddCoverInteger.jump P x d z = OddCoverInteger.jump Q x d z := by
    intro z hz d
    simp only [OddCoverInteger.jump,h z hz]
  have hg : ∀ d, OddCoverInteger.gain F P x d = OddCoverInteger.gain F Q x d :=
    fun d => Finset.sup_congr rfl fun z hz => hj z hz d
  unfold x at hv hj hg
  simp only [OddCoverInteger.secondary,hv,hj y hy,hg]

def geometric (a : Instance) :=
  (frame16 a.shape).active.sup fun y =>
    ∑ u ∈ range 12, ∑ v ∈ range 9,
      rounded (OddCoverInteger.refined (frame16 a.shape) (original a u v)
        (decodeQ16 a.mark) u v y) (denX u * denY v)

theorem geometric_eq (a : Instance) (hs : a.shape < 6) (hm : a.mark < 280) :
    geometric a = secondSum a := by
  rw [← grid_eq a hs hm]
  apply Finset.sup_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [den_eq,refined_ext hy (factors a hs u v)]
end
end OddDirect25
#print axioms OddDirect25.geometric_eq
