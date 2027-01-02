import Jobs26
import PruneBlock26x0
import PruneBlock26x1
import PruneBlock26x2
import PruneBlock26x3
import PruneBlock26x4
import PruneBlock26x5

namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25
noncomputable section
set_option maxRecDepth 70000
set_option maxHeartbeats 90000000
set_option Elab.async false

def routes : List (List Route26) := [
  routes000,routes001,routes002,routes003,routes004,routes005,
  routes006,routes007,routes008,routes009,routes010,routes011,
  routes012,routes013,routes014,routes015,routes016,routes017,
  routes018,routes019,routes020,routes021,routes022,routes023]

theorem certs : AllGood IndependentData CommonData routes :=
  ⟨pass000,pass001,pass002,pass003,pass004,pass005,
   pass006,pass007,pass008,pass009,pass010,pass011,
   pass012,pass013,pass014,pass015,pass016,pass017,
   pass018,pass019,pass020,pass021,pass022,pass023,trivial⟩

def outstanding := jobs CommonData routes

theorem job_count : outstanding.length = 21357 := by decide +kernel

theorem full_count :
    routes.flatten.length = 2808 ∧
    (routes.flatten.filter (fun r => r.2.1 == 140)).length = 18 := by decide +kernel

end
end CommonCorner26
#print axioms CommonCorner26.certs
#print axioms CommonCorner26.job_count
#print axioms CommonCorner26.full_count
