import Fixed16

/-! Index the proposed nonzero light coefficients without finitely
enumerating functions. The equal-index pair has just one positive digit. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

abbrev Index16 := (Fin 7 × Fin 7) × Bool × Fin 16

def pairMask (p : Fin 7 × Fin 7) :=
  if p.1 = p.2 then (2:ℕ)^p.1.val else 2^p.1.val + 2^p.2.val

theorem tagMask_eq (p : Fin 7 × Fin 7) : tagMask (lightVec p) = pairMask p := by
  obtain ⟨a,b⟩ := p
  by_cases h : a = b
  · subst b
    simp [tagMask,lightVec,pairMask]
  · have he (j : Fin 7) : (if lightVec (a,b) j = 0 then 0 else (2:ℕ)^j.val) =
        (if j = a then (2:ℕ)^j.val else 0) + (if j = b then (2:ℕ)^j.val else 0) := by
      simp only [lightVec]
      split_ifs <;> first | omega | simp_all
    simp only [tagMask,he,sum_add_distrib]
    simp [pairMask,h]

def indices16 : List Index16 :=
  (List.finRange 7).flatMap fun a =>
    (List.finRange 7).flatMap fun b =>
      if a ≤ b ∧ 0 < b then
        [false,true].flatMap fun s => (List.finRange 16).map fun i => ((a,b),s,i)
      else []

def present16 (x : Index16) :=
  decide (0 < (lightBook (pairMask x.1) x.2.1 x.2.2).1)

lemma index_mem16 (p : Fin 7 × Fin 7) (hp : p ∈ lightPairs) (s : Bool) (i : Fin 16) :
    (p,s,i) ∈ indices16 := by
  obtain ⟨a,b⟩ := p
  have h : a ≤ b ∧ 0 < b := (mem_filter.mp hp).2
  refine List.mem_flatMap.mpr ⟨a,List.mem_finRange _, List.mem_flatMap.mpr
    ⟨b,List.mem_finRange _,?_⟩⟩
  rw [if_pos h]
  exact List.mem_flatMap.mpr ⟨s,by cases s <;> simp,
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

theorem index_counts16 :
    indices16.length = 864 ∧ (indices16.filter present16).length = 187 := by decide +kernel


end
end OddCoverInteger
#print axioms OddCoverInteger.tagMask_eq
#print axioms OddCoverInteger.index_counts16
