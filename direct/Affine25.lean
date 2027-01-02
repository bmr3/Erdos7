import Link25

/- A compressed certificate for every refined layer of a central first tariff.
   We maximize only six lists of coefficients, respecting the doubled u=1 weight. -/
namespace OddDirect25
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option Elab.async false

structure Plane where
  base : Nat
  alongRow : Nat
  alongColumn : Nat
  mass : Nat

def U (u : Nat) := min u 2
def V (v : Nat) := min v 1

theorem wt_anchor (a : Instance) (u v z : Nat) :
    weight a u v z = weight a (U u) (V v) z := by
  have h0 : (U u == 0) = (u == 0) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq,U]; omega
  have h1 : (U u == 1) = (u == 1) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq,U]; omega
  have h2 : (V v == 0) = (v == 0) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq,V]; omega
  simp only [weight,h0,h1,h2]

def unitPrice (a : Instance) := ∀ z ∈ cells a.shape, w a z = 1000

theorem central {a : Instance} (ha : unitPrice a) {z : Nat} (hz : z ∈ cells a.shape)
    (n : Nat) : tariff a z n = a.rate * (n-2) := by
  rw [tariff,ha z hz,Nat.mul_right_comm a.rate 1000 (n-2)]
  omega

def along (a : Instance) (u v r z : Nat) :=
  weight a u v z * (load a u v r z - 2)
def dr (a : Instance) (u v r z : Nat) := weight a u v z * row r z
def dc (a : Instance) (u v r z : Nat) := weight a u v z * col a.shape r z

def planeCheck (a : Instance) (x y : Nat) (b : Plane) :=
  (cells a.shape).all (fun z => decide (weight a x y z ≤ b.mass)) &&
  (List.range 140).all (fun r =>
    decide (((cells a.shape).map (along a x y r)).sum ≤ b.base) &&
    decide (((cells a.shape).map (dr a x y r)).sum ≤ b.alongRow) &&
    decide (((cells a.shape).map (dc a x y r)).sum ≤ b.alongColumn))

theorem growth {a : Instance} (ha : unitPrice a) (u v r : Nat)
    {z : Nat} (hz : z ∈ cells a.shape) :
    val a u v r z 0 ≤ a.rate * (along a (U u) (V v) r z +
      (u-U u) * dr a (U u) (V v) r z + (v-V v) * dc a (U u) (V v) r z) := by
  have hu := Nat.sub_add_cancel (Nat.min_le_left u 2)
  have hv := Nat.sub_add_cancel (Nat.min_le_left v 1)
  have line : load a u v r z = load a (U u) (V v) r z +
      (u-U u)*row r z + (v-V v)*col a.shape r z := by
    have h1 := congrArg (fun k => k * row r z) hu
    have h2 := congrArg (fun k => k * col a.shape r z) hv
    simp only [Nat.add_mul] at h1 h2
    unfold load U V
    omega
  rw [val,Nat.add_zero,central ha hz,wt_anchor,Nat.mul_left_comm]
  unfold along dr dc
  apply Nat.mul_le_mul_left
  rw [Nat.mul_left_comm (u-U u),Nat.mul_left_comm (v-V v),← Nat.mul_add,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  rw [line]
  omega

theorem sum_growth {a : Instance} (ha : unitPrice a) (u v r : Nat)
    (l : List Nat) (hl : ∀ z ∈ l, z ∈ cells a.shape) :
    (l.map (fun z => val a u v r z 0)).sum ≤ a.rate *
      ((l.map (along a (U u) (V v) r)).sum +
        (u-U u)*(l.map (dr a (U u) (V v) r)).sum +
        (v-V v)*(l.map (dc a (U u) (V v) r)).sum) := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    have g := growth ha u v r (hl z List.mem_cons_self)
    have h := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add] at g h ⊢
    omega

theorem jumpBound {a : Instance} (ha : unitPrice a) (u v r d : Nat)
    {z : Nat} (hz : z ∈ cells a.shape) {m : Nat} (hw : weight a (U u) (V v) z ≤ m) :
    jump a u v r z d ≤ a.rate * (m*d) := by
  simp only [jump,val,central ha hz,Nat.add_zero]
  rw [wt_anchor]
  rw [← Nat.mul_sub,← Nat.mul_sub,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul hw (by omega)
def estimate (b : Plane) (a : Instance) (u v : Nat) :=
  a.rate * (b.base + (u-U u)*b.alongRow + (v-V v)*b.alongColumn + b.mass*size u v)

theorem secondary_le {a : Instance} (ha : unitPrice a) (u v : Nat) {b : Plane}
    (hb : planeCheck a (U u) (V v) b = true) {y : Nat} (hy : y ∈ cells a.shape)
    {r : Nat} (hr : r ∈ List.range 140) :
    secondary a u v r y ≤ estimate b a u v := by
  simp only [planeCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨h0,h1⟩,h2⟩ := hb.2 r hr
  rw [secondary,estimate,Nat.mul_add]
  refine Nat.add_le_add (Nat.le_trans (sum_growth ha u v r _ (fun _ hz => hz)) ?_) ?_
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add h0 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2))
  apply Nat.max_le.mpr
  refine ⟨jumpBound ha u v r _ hy (hb.1 y hy),?_⟩
  have hs : 1+(size u v-1)=size u v := by
    have hs : 0 < size u v := Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)
    omega
  have hh := jumpBound ha u v r 1 hy (hb.1 y hy)
  have hh' : gain a u v r ≤ a.rate * (b.mass*(size u v-1)) :=
    maxBound (fun z hz => jumpBound ha u v r _ hz (hb.1 z hz))
  have h := Nat.add_le_add hh hh'
  rw [← Nat.mul_add,← Nat.mul_add,hs] at h
  exact h

theorem envelope {a : Instance} (ha : unitPrice a) (assign : Nat → Nat → Plane)
    (h : ∀ u v, planeCheck a (U u) (V v) (assign (U u) (V v)) = true) :
    secondSum a ≤ boxSum (fun u v =>
      rounded (estimate (assign (U u) (V v)) a u v) (den u v)) := by
  apply maxBound
  intro y hy
  apply sumBound
  intro u _
  apply sumBound
  intro v _
  have h' := maxBound (l:=List.range 140)
    (f:=fun r => secondary a u v r y) (fun r hr => secondary_le ha u v (h u v) hy hr)
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h' _) _)

end OddDirect25
#print axioms OddDirect25.envelope
