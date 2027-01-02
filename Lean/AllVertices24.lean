import RouteBlock0
import RouteBlock1
import RouteBlock2
import RouteBlock3
import RouteBlock4
namespace OddCoverReplay24
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000
set_option Elab.async false
theorem fullLinks : ∀ xs ∈ IndependentData, RoutedBlock xs := by
  unfold IndependentData
  apply addRouted link000
  apply addRouted link001
  apply addRouted link002
  apply addRouted link003
  apply addRouted link004
  apply addRouted link005
  apply addRouted link006
  apply addRouted link007
  apply addRouted link008
  apply addRouted link009
  apply addRouted link010
  apply addRouted link011
  apply addRouted link012
  apply addRouted link013
  apply addRouted link014
  apply addRouted link015
  apply addRouted link016
  apply addRouted link017
  apply addRouted link018
  apply addRouted link019
  apply addRouted link020
  apply addRouted link021
  apply addRouted link022
  apply addRouted link023
  apply addRouted link024
  apply addRouted link025
  apply addRouted link026
  apply addRouted link027
  apply addRouted link028
  apply addRouted link029
  apply addRouted link030
  apply addRouted link031
  apply addRouted link032
  apply addRouted link033
  apply addRouted link034
  apply addRouted link035
  apply addRouted link036
  apply addRouted link037
  apply addRouted link038
  apply addRouted link039
  apply addRouted link040
  apply addRouted link041
  apply addRouted link042
  apply addRouted link043
  apply addRouted link044
  apply addRouted link045
  apply addRouted link046
  apply addRouted link047
  apply addRouted link048
  apply addRouted link049
  apply addRouted link050
  apply addRouted link051
  apply addRouted link052
  apply addRouted link053
  apply addRouted link054
  apply addRouted link055
  apply addRouted link056
  apply addRouted link057
  apply addRouted link058
  apply addRouted link059
  apply addRouted link060
  apply addRouted link061
  apply addRouted link062
  apply addRouted link063
  apply addRouted link064
  apply addRouted link065
  apply addRouted link066
  apply addRouted link067
  apply addRouted link068
  apply addRouted link069
  apply addRouted link070
  apply addRouted link071
  apply addRouted link072
  apply addRouted link073
  apply addRouted link074
  apply addRouted link075
  apply addRouted link076
  apply addRouted link077
  apply addRouted link078
  apply addRouted link079
  apply addRouted link080
  apply addRouted link081
  apply addRouted link082
  apply addRouted link083
  apply addRouted link084
  apply addRouted link085
  apply addRouted link086
  apply addRouted link087
  apply addRouted link088
  apply addRouted link089
  apply addRouted link090
  apply addRouted link091
  apply addRouted link092
  apply addRouted link093
  apply addRouted link094
  simp

/-- Every unmasked coordinate is paid by its own bill. Every masked one
has a record of the same profile and group paying all 280 alternatives
against a budget at most that of this original coordinate. -/
theorem allVertices : ∀ xs ∈ IndependentData, ∀ e ∈ xs, ∀ j < 140,
    if digit e.aux j = 0 then bill e.amounts j ≤ allowance e.tag e.g j
    else routed e j := by
  intro xs hx e he j hj
  split
  · exact (allIndependent xs hx e he).2 j hj (by assumption)
  · exact fullLinks xs hx e he j (by assumption)

end OddCoverReplay24
#print axioms OddCoverReplay24.allVertices
