import DirectRows20

/-! Exact count of direct conditioned bills after identifying row
classes. The 1 428 secondary columns are left unchanged. -/
namespace OddCoverDirect20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger
  OddCoverCoarse OddCoverSlots OddCoverSummary OddCoverSecondary OddCoverVectors
open scoped Classical
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 38000
set_option Elab.async false
attribute [local irreducible] vectorMain vectorMiddle pairedMain18

structure Later20 : Prop where
  middle : ∀ a ∈ vectorMiddle, Reduced a (midEntry a.info.key)
  ordinary : ∀ a e w, (a,e,w) ∈ pairedMain18 → Reduced a e
  secondary : GroupedCaps18

theorem later_iff : Later20 ↔ Later18 := by
  constructor
  · exact fun h => ⟨fun a ha => (reduced_iff ..).mp (h.middle a ha),
      fun a e w hw => (reduced_iff ..).mp (h.ordinary a e w hw),h.secondary⟩
  · exact fun h => ⟨fun a ha => (reduced_iff ..).mpr (h.middle a ha),
      fun a e w hw => (reduced_iff ..).mpr (h.ordinary a e w hw),h.secondary⟩

def jobs (a : Entry) (e : Source20) := (keep a e).length * Fintype.card VertY

def middleCount := (vectorMiddle.map fun a => jobs a (midEntry a.info.key)).sum
def ordered := pairedMain18.map fun z => jobs z.1 z.2.1
def ordinaryCount := ordered.sum

theorem middle_count : middleCount = 21000 := by decide +kernel

private theorem part0 : (ordered.take 380).sum = 50316 := by decide +kernel
private theorem part1 : ((ordered.drop 380).take 380).sum = 49112 := by decide +kernel
private theorem part2 : ((ordered.drop 760).take 380).sum = 50904 := by decide +kernel
private theorem part3 : ((ordered.drop 1140).take 380).sum = 51352 := by decide +kernel
private theorem part4 : (ordered.drop 1520).sum = 52304 := by decide +kernel

attribute [local irreducible] ordered

theorem ordinary_count : ordinaryCount = 253988 := by
  rw [ordinaryCount,← List.sum_take_add_sum_drop ordered 380,part0,
    ← List.sum_take_add_sum_drop (ordered.drop 380) 380,part1,List.drop_drop,
    ← List.sum_take_add_sum_drop (ordered.drop 760) 380,part2,List.drop_drop,
    ← List.sum_take_add_sum_drop (ordered.drop 1140) 380,part3,List.drop_drop,part4]
  rfl

theorem direct_count : middleCount + ordinaryCount = 274988 := by
  rw [middle_count,ordinary_count]

theorem later_count : middleCount + ordinaryCount + columns18.length * 140 = 474908 := by
  rw [direct_count,columns18_count]

end
end OddCoverDirect20
#print axioms OddCoverDirect20.later_iff
#print axioms OddCoverDirect20.direct_count
#print axioms OddCoverDirect20.later_count
