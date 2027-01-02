import SourceRates26
import LocalMax25
namespace OddCoverTail26
open OddCoverReserve OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverInteger Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] frame16 index factor coefficient

abbrev C : ℕ := 41309500

theorem arm0 : ∀ i : Fin 16, coefficient 134 1 false i = 0 := by decide +kernel
theorem arm1 : ∀ i : Fin 16, coefficient 134 1 true i = if i.val = 0 then C else 0 :=
  by decide +kernel

theorem raw_linear (m n : ℕ) :
    ((List.finRange 16).map fun i =>
      (coefficient 134 1 false i * m + coefficient 134 1 true i * 154)
         * (n - (i.val+1))).sum = C * 154 * (n-1) := by
  let H := fun i : Fin 16 => (coefficient 134 1 false i * m + coefficient 134 1 true i * 154)
      * (n - (i.val+1))
  have hz : ((List.finRange 16).tail.map H).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have hh : ∀ t : Fin 16, t ∈ (List.finRange 16).tail → t.val ≠ 0 := by decide +kernel
    simp only [H,arm0,arm1,if_neg (hh _ hi),Nat.zero_mul,Nat.add_zero]
  have h₁ : List.finRange 16 = 0 :: (List.finRange 16).tail := by decide +kernel
  change ((List.finRange 16).map H).sum = _
  rw [h₁,List.map_cons,List.sum_cons,hz,Nat.add_zero]
  simp only [H,arm0,arm1,Nat.zero_mul,Nat.zero_add,Fin.val_zero,if_true]

theorem up_cancel (n : ℕ) : up (n*154*1000) 154000 = n := by
  unfold up
  omega

def central (e : Entry) (z : Grid) : Bool :=
  let j := index e.shape z
  e.w j 0 == 0 && e.w j 1 == 1000 && e.w j 2 == 0

theorem linear {e : Entry} {z : Grid} (h : central e z = true) (n : ℕ) :
    continuation 134 e z n = C * (n-1) := by
  simp only [central,Bool.and_eq_true,beq_iff_eq] at h
  let F := frame16 e.shape
  let x := (decodeQ16 e.xi7).score F z
  let y := if e.extra < 280 then (decodeQ16 e.extra).score F z else 0
  let f := fun k : Fin 3 =>
    let d := 203-49*k.val
    let m := d - (42*x + 6*y - 49*k.val)
    let raw := ((List.finRange 16).map fun i =>
      (coefficient 134 k false i * m + coefficient 134 k true i * d) * (n - (i.val+1))).sum
    up (raw * e.w (index e.shape z) k.val) (1000*d)
  have hz (k : Fin 3) (hk : e.w (index e.shape z) k.val = 0) : f k = 0 := by
    simp only [f,hk,Nat.mul_zero]
    have hq : ∀ g : Fin 3, up 0 (1000*(203-49*g.val)) = 0 := by decide +kernel
    exact hq k
  have hc : f 1 = C*(n-1) := by
    change up ((((List.finRange 16).map fun i =>
      (coefficient 134 1 false i * (154 - (42*x + 6*y - 49)) + coefficient 134 1 true i * 154)
        * (n - (i.val+1))).sum) * e.w (index e.shape z) 1) 154000 = _
    rw [raw_linear,h.1.2, Nat.mul_right_comm C 154 (n-1),up_cancel]
  change ((List.finRange 3).map f).sum = _
  rw [show List.finRange 3 = [0,1,2] by decide +kernel]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hz 0 h.1.1,hz 2 h.2,hc,
    Nat.zero_add,Nat.add_zero]
end
end OddCoverTail26
#print axioms OddCoverTail26.linear
