import Link25
import Reference25
/- The same singleton persists through the two finite sums.
   In particular it cannot be moved after a layer has been evaluated. -/
namespace OddDirect25
open Finset OddCoverShape OddCoverGroups
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option Elab.async false

def enc (z : Grid) := z.1.val*4 + z.2.val
def pl (r : Places) := r.1.val*28 + r.2.1.val*7 + r.2.2.val
def Pr (a : Instance) (u v : Nat) : OddCoverInteger.Price :=
  fun z n => weight a u v (enc z) * tariff a (enc z) n

theorem pl_lt (r : Places) : pl r < 140 := by unfold pl; omega
theorem pl_inv (r : Places) : decodeV16 (pl r) = r := by
  unfold decodeV16 pl
  simp only [Prod.ext_iff,Fin.ext_iff]
  omega

theorem support : ∀ s : Fin 6, ∀ z : Grid,
    z ∈ (frame16 s.val).active ↔ enc z ∈ cells s.val := by decide +kernel

theorem block : ∀ s : Fin 6, ∀ z : Grid, z ∈ (frame16 s.val).active →
    ((frame16 s.val).block z).val =
    let t := (if enc z/4 < 2 then 0 else 4) + enc z%4
    let x := if s.val == 0 || s.val == 1 || s.val == 5 then 0 else 4
    t - (if x < t then 1 else 0) := by decide +kernel

theorem address {s : Nat} (hs : s < 6) {z : Grid} (hz : z ∈ (frame16 s).active)
    (p : Nat) :
    row p (enc z) = (if (decodeV16 p).1 = z.1 then 1 else 0) ∧
    col s p (enc z) = ((if (decodeV16 p).2.1 = z.2 then 1 else 0) +
      (if (decodeV16 p).2.2 = (frame16 s).block z then 1 else 0)) := by
  have hb := block ⟨s,hs⟩ z hz
  change ((frame16 s).block z).val = _ at hb
  simp only [row,col,decodeV16,beq_iff_eq,Fin.ext_iff]
  rw [hb]
  simp only [enc]
  have e₁ : p % 140 / 28 = p / 28 % 5 := by omega
  have e₂ : p % 28 / 7 = p / 7 % 4 := by omega
  have e₃ : (z.1.val * 4 + z.2.val)/4 = z.1.val := by omega
  have e₄ : (z.1.val * 4 + z.2.val)%4 = z.2.val := by omega
  simp only [e₁,e₂,e₃,e₄, and_self]

theorem load_eq (a : Instance) (hs : a.shape < 6) (hm : a.mark < 280)
    (u v : Nat) (r : Places) (z : Grid) (hz : z ∈ (frame16 a.shape).active) :
    OddCoverInteger.restLoad (frame16 a.shape) (decodeQ16 a.mark) u v r z =
      load a u v (pl r) (enc z) := by
  have e := address hs hz a.mark
  have ep := address hs hz (pl r)
  rw [pl_inv] at ep
  have eb : (decodeQ16 a.mark).1 = branch z.1 ↔
       a.mark/140 = (if enc z/4 < 2 then 0 else 1) := by
    simp only [decodeQ16,branch,Fin.ext_iff,enc]
    split_ifs <;> simp <;> omega
  simp only [OddCoverInteger.restLoad,Quad.score,load,score,e.1,e.2,ep.1,ep.2,
    beq_iff_eq,← eb,Nat.add_assoc,Nat.mul_add,mul_ite,Nat.mul_one,Nat.mul_zero]
  rfl

theorem vm_ge {α : Type} (l : List α) (f : α → Nat) {i : α} (hi : i ∈ l) :
    f i ≤ vmax l f := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem value_eq (a : Instance) (hs : a.shape < 6) (hm : a.mark < 280)
    (u v : Nat) (r : Places) :
    OddCoverInteger.value (frame16 a.shape) (Pr a u v)
      (OddCoverInteger.restLoad (frame16 a.shape) (decodeQ16 a.mark) u v r) =
        total a u v (pl r) := by
  have hd : (cells a.shape).Nodup := List.Nodup.filter _ List.nodup_range
  unfold total
  rw [← List.sum_toFinset _ hd]
  apply Finset.sum_bij (fun z _ => enc z)
  · intro z hz
    exact List.mem_toFinset.mpr ((support ⟨_,hs⟩ z).mp hz)
  · intro x _ y _ h
    simp only [enc] at h
    simp only [Prod.ext_iff,Fin.ext_iff]
    omega
  · intro t ht
    have h : t < 20 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
    let z : Grid := (⟨t/4,by omega⟩,⟨t%4,by omega⟩)
    have he : enc z = t := by simp [enc,z]; omega
    refine ⟨z,?_,he⟩
    apply (support ⟨_,hs⟩ z).mpr
    rw [he]
    exact List.mem_toFinset.mp ht
  · intro z hz
    rw [load_eq a hs hm u v r z hz]
    rfl

theorem jump_eq (a : Instance) (hs : a.shape < 6) (hm : a.mark < 280)
    (u v : Nat) (r : Places) (z : Grid) (hz : z ∈ (frame16 a.shape).active) (d : Nat) :
    OddCoverInteger.jump (Pr a u v)
      (OddCoverInteger.restLoad (frame16 a.shape) (decodeQ16 a.mark) u v r)
        d z = jump a u v (pl r) (enc z) d := by
  simp only [OddCoverInteger.jump,load_eq a hs hm u v r z hz,jump,val,Pr,Nat.add_zero]

theorem sup_eq_vmax {α : Type} {I : Finset α} {l : List Nat} (φ : α → Nat)
    {f : α → Nat} {g : Nat → Nat} (into : ∀ x ∈ I, φ x ∈ l)
    (onto : ∀ n ∈ l, ∃ x ∈ I, φ x = n) (agree : ∀ x ∈ I, f x = g (φ x)) :
    I.sup f = vmax l g := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro x hx
    rw [agree x hx]
    exact vm_ge l g (into x hx)
  · apply maxBound
    intro n hn
    obtain ⟨x,hx,rfl⟩ := onto n hn
    rw [← agree x hx]
    exact Finset.le_sup hx

theorem active_max {s : Nat} (hs : s < 6) {f : Grid → Nat} {g : Nat → Nat}
    (agree : ∀ z ∈ (frame16 s).active, f z = g (enc z)) :
    (frame16 s).active.sup f = vmax (cells s) g := by
  apply sup_eq_vmax enc (fun z hz => (support ⟨_,hs⟩ z).mp hz) _ agree
  intro t ht
  have h : t < 20 := List.mem_range.mp (List.mem_filter.mp ht).1
  let z : Grid := (⟨t/4,by omega⟩,⟨t%4,by omega⟩)
  have he : enc z = t := by simp [enc,z]; omega
  refine ⟨z,?_,he⟩
  exact (support ⟨_,hs⟩ z).mpr (he.symm ▸ ht)

theorem second_grid (a : Instance) (hs : a.shape < 6) (hm : a.mark < 280)
    (u v : Nat) (y : Grid) (hy : y ∈ (frame16 a.shape).active) :
    rounded (OddCoverInteger.refined (frame16 a.shape) (Pr a u v)
      (decodeQ16 a.mark) u v y) (den u v) = second a u v (enc y) := by
  unfold second
  apply congrArg (fun n => rounded n (den u v))
  unfold OddCoverInteger.refined
  apply sup_eq_vmax pl (fun r _ => List.mem_range.mpr (pl_lt r))
  · intro p hp
    have h : p < 140 := List.mem_range.mp hp
    refine ⟨decodeV16 p, mem_univ _, ?_⟩
    change (p / 28 % 5)*28+(p / 7 % 4)*7+p % 7 = p
    omega
  intro r _
  have hd : 1 + ((u+1)*(v+1)-1) = size u v := by
    have ht : 0 < (u+1)*(v+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    unfold size
    omega
  simp only [OddCoverInteger.secondary,secondary,hd,jump_eq a hs hm u v r y hy,
    value_eq a hs hm u v r]
  unfold OddCoverInteger.gain gain
  have hg := active_max hs
    (f := OddCoverInteger.jump (Pr a u v)
      (OddCoverInteger.restLoad (frame16 a.shape) (decodeQ16 a.mark) u v r) (size u v - 1))
    (g := fun z => jump a u v (pl r) z (size u v - 1))
    (fun z hz => jump_eq a hs hm u v r z hz (size u v - 1))
  exact congrArg (fun n => total a u v (pl r) + max (jump a u v (pl r) (enc y) (size u v))
    (jump a u v (pl r) (enc y) 1 + n)) hg

def gridSum (a : Instance) :=
  (frame16 a.shape).active.sup fun y =>
    ∑ u ∈ range 12, ∑ v ∈ range 9,
      rounded (OddCoverInteger.refined (frame16 a.shape) (Pr a u v)
        (decodeQ16 a.mark) u v y) (den u v)

theorem range_fin (n : Nat) : (List.range n).toFinset = range n := by
  ext z
  simp

theorem grid_eq (a : Instance) (hs : a.shape < 6) (hm : a.mark < 280) :
    gridSum a = secondSum a := by
  apply active_max hs
  intro y hy
  unfold boxSum
  rw [← List.sum_toFinset _ List.nodup_range,range_fin]
  apply Finset.sum_congr rfl
  intro u _
  rw [← List.sum_toFinset _ List.nodup_range,range_fin]
  exact Finset.sum_congr rfl fun v _ => second_grid a hs hm u v y hy

end
end OddDirect25
#print axioms OddDirect25.grid_eq
