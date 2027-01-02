import Affine25
namespace OddDirect25
set_option maxRecDepth 40000
set_option maxHeartbeats 100000000
set_option Elab.async false

def middle : Instance :=
  ⟨1,242,27,22,0xfa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000,216196296⟩

def planes (u v : Nat) : Plane :=
  if u == 0 then (if v == 0 then ⟨540,2176,2176,64⟩ else ⟨260,2176,116,16⟩)
  else if u == 1 then (if v == 0 then ⟨760,2176,2176,64⟩ else ⟨336,2176,128,16⟩)
  else if v == 0 then ⟨490,110,2176,32⟩ else ⟨200,32,64,8⟩

theorem plane00 : planeCheck middle 0 0 (planes 0 0) = true := by decide +kernel
theorem plane01 : planeCheck middle 0 1 (planes 0 1) = true := by decide +kernel
theorem plane10 : planeCheck middle 1 0 (planes 1 0) = true := by decide +kernel
theorem plane11 : planeCheck middle 1 1 (planes 1 1) = true := by decide +kernel
theorem plane20 : planeCheck middle 2 0 (planes 2 0) = true := by decide +kernel
theorem plane21 : planeCheck middle 2 1 (planes 2 1) = true := by decide +kernel

theorem middleEnvelope : ∀ u v, planeCheck middle (U u) (V v) (planes (U u) (V v)) = true := by
  intro u v
  have hu : U u = 0 ∨ U u = 1 ∨ U u = 2 := by unfold U; omega
  have hv : V v = 0 ∨ V v = 1 := by unfold V; omega
  rcases hu with hu|hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv]
  · exact plane00
  · exact plane01
  · exact plane10
  · exact plane11
  · exact plane20
  · exact plane21

theorem middlePaid : secondSum middle ≤ 3042923110 := by
  have h : unitPrice middle := by
    have hw : (cells middle.shape).all (fun z => w middle z == 1000) = true := by decide +kernel
    exact fun z hz => beq_iff_eq.mp (List.all_eq_true.mp hw z hz)
  exact Nat.le_trans (envelope h planes middleEnvelope) (by decide +kernel)
end OddDirect25
#print axioms OddDirect25.middlePaid
