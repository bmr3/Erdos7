import Picks27
namespace Common27
open OddCoverReplay24 OddCoverReplay25 CommonCorner26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] pool rowTests plan IndependentData CommonData

def finalBatch (s : Batch × List ℕ) :=
  after IndependentData rowTests (runBatch IndependentData pool s.1) s.2
def remaining := plan.flatMap finalBatch
def Pending : Prop := ∀ j ∈ remaining, Owed j

theorem initial (hs : Splits IndependentData) (hp : Pending) : InitialBills := by
  apply byJobs (S:=plan.map Prod.fst) (by simpa only [List.map_map,Function.comp_def] using paired)
    sound_pool hs
  intro j hj
  obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp hj
  obtain ⟨s,h0,rfl⟩ := List.mem_map.mp hg
  rcases after_ok (is:=s.2) hs certifiedRows hm with hu|hu
  · exact hp _ (List.mem_flatMap.mpr ⟨s,h0,hu⟩)
  · exact hu

end
end Common27
#print axioms Common27.initial
