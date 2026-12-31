import Trace20
import Local20
import Window20
import Combined19

/-! For every address, each rejected pair is covered by a retained
pair in every layer. Addresses outside the two validated lists may
always fall back to retaining every pair. -/
namespace OddCoverBits20
open Finset OddCoverLive OddCoverShape OddCoverGroups OddCoverRows18
  OddCoverRows19 OddCoverSlots OddCoverPacked OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def sideOf (g : ℕ) := (frame16 (g/560)).b

def retain20 (g : ℕ) (p : Places) : Finset VertY :=
  if valid g then (chosen g (sideOf g) p.2).toFinset else univ

theorem here_sound {g : ℕ} (h : valid g = true) (p : Places) (flat : Bool)
    (r : Row) (c j : Col) (k : ℕ)
    (hp : here (book (sideOf g)) flat (offset g + code p.2) r c j k = true) :
    policy g p flat r c j k := by
  have hn := (Bool.and_eq_true_iff.mp h).2
  have hr := List.all_eq_true.mp hn r (List.mem_finRange r)
  have hi := List.all_eq_true.mp hr c (List.mem_finRange c)
  exact localOk g (sideOf g) r c j _ _ p flat k
    (List.all_eq_true.mp hi j (List.mem_finRange j)) hp

theorem geometry20 {g : ℕ} (h : valid g = true) (p : Places) (s t : VertY)
    (hr : Route (sideOf g) (offset g + code p.2) s t) :
    geometry g p s t := by
  refine ⟨trace_pass hr.1 (here_sound h p false),?_,?_⟩
  · intro k
    obtain ⟨K,hK⟩ := hr.2.1 k
    exact ⟨K,trace_pass hK (here_sound h p true)⟩
  · intro c
    obtain ⟨C,hC⟩ := hr.2.2 c
    exact ⟨C,trace_pass hC (here_sound h p true)⟩

theorem good20 : Good retain20 := by
  intro g r p s hs
  by_cases h : valid g = true
  · have hr : slice g (book (sideOf g)).root = all28 :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    have hv : (book (sideOf g)).root.testBit (offset g + code p.2) = true := by
      rw [← slice_spec,hr,whole]
    have mem (y : VertY) : y ∈ retain20 g p ↔
        ((book (sideOf g)).keep y).testBit (offset g + code p.2) = true := by
      simp only [retain20,h,if_true,chosen,List.mem_toFinset,List.mem_filter,in_axis,true_and]
    obtain ⟨t,ht,he⟩ := route20 (sideOf g) _ s hv
      (Bool.eq_false_iff.mpr (fun hx => hs ((mem s).mpr hx)))
    exact ⟨t,(mem t).mpr ht,geometry_sound r (geometry20 h p s t he)⟩
  · simp [retain20,h] at hs

theorem initial_iff : CostCaps17 rates16 ↔ Tables retain20 := tables_iff good20

end
end OddCoverBits20
#print axioms OddCoverBits20.good20
#print axioms OddCoverBits20.initial_iff
