import SummaryA16
import SummaryB16
import SummaryC16
import SummaryD16

namespace OddCoverSummary
open OddCoverShape OddCoverReserve
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

def coarseRows :=
  ((((((rows 0 OddCoverSummary.coarse0) ++
  (rows 0 OddCoverSummary.coarse1)) ++
  ((rows 0 OddCoverSummary.coarse2) ++
  ((rows 0 OddCoverSummary.coarse3) ++
  (rows 0 OddCoverSummary.coarse4)))) ++
  (((rows 0 OddCoverSummary.coarse5) ++
  (rows 0 OddCoverSummary.coarse6)) ++
  ((rows 0 OddCoverSummary.coarse7) ++
  ((rows 0 OddCoverSummary.coarse8) ++
  (rows 0 OddCoverSummary.coarse9))))) ++
  ((((rows 0 OddCoverSummary.coarse10) ++
  (rows 0 OddCoverSummary.coarse11)) ++
  ((rows 0 OddCoverSummary.coarse12) ++
  ((rows 0 OddCoverSummary.coarse13) ++
  (rows 0 OddCoverSummary.coarse14)))) ++
  (((rows 0 OddCoverSummary.coarse15) ++
  (rows 0 OddCoverSummary.coarse16)) ++
  ((rows 0 OddCoverSummary.coarse17) ++
  ((rows 0 OddCoverSummary.coarse18) ++
  (rows 0 OddCoverSummary.coarse19)))))) ++
  (((((rows 0 OddCoverSummary.coarse20) ++
  (rows 0 OddCoverSummary.coarse21)) ++
  ((rows 0 OddCoverSummary.coarse22) ++
  ((rows 0 OddCoverSummary.coarse23) ++
  (rows 0 OddCoverSummary.coarse24)))) ++
  (((rows 0 OddCoverSummary.coarse25) ++
  (rows 0 OddCoverSummary.coarse26)) ++
  ((rows 0 OddCoverSummary.coarse27) ++
  ((rows 0 OddCoverSummary.coarse28) ++
  (rows 0 OddCoverSummary.coarse29))))) ++
  ((((rows 0 OddCoverSummary.coarse30) ++
  (rows 0 OddCoverSummary.coarse31)) ++
  ((rows 0 OddCoverSummary.coarse32) ++
  ((rows 0 OddCoverSummary.coarse33) ++
  (rows 0 OddCoverSummary.coarse34)))) ++
  (((rows 0 OddCoverSummary.coarse35) ++
  ((rows 0 OddCoverSummary.coarse36) ++
  (rows 0 OddCoverSummary.coarse37))) ++
  ((rows 0 OddCoverSummary.coarse38) ++
  ((rows 0 OddCoverSummary.coarse39) ++
  (rows 0 OddCoverSummary.coarse40)))))))

theorem coarse_ok : Valid 0 38586 0 235200 coarseRows :=
  (merge (merge (merge (merge (merge ok_coarse0
    ok_coarse1 (by decide) (by decide))
    (merge ok_coarse2
    (merge ok_coarse3
    ok_coarse4 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (merge (merge ok_coarse5
    ok_coarse6 (by decide) (by decide))
    (merge ok_coarse7
    (merge ok_coarse8
    ok_coarse9 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (merge (merge (merge ok_coarse10
    ok_coarse11 (by decide) (by decide))
    (merge ok_coarse12
    (merge ok_coarse13
    ok_coarse14 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (merge (merge ok_coarse15
    ok_coarse16 (by decide) (by decide))
    (merge ok_coarse17
    (merge ok_coarse18
    ok_coarse19 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (merge (merge (merge (merge ok_coarse20
    ok_coarse21 (by decide) (by decide))
    (merge ok_coarse22
    (merge ok_coarse23
    ok_coarse24 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (merge (merge ok_coarse25
    ok_coarse26 (by decide) (by decide))
    (merge ok_coarse27
    (merge ok_coarse28
    ok_coarse29 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (merge (merge (merge ok_coarse30
    ok_coarse31 (by decide) (by decide))
    (merge ok_coarse32
    (merge ok_coarse33
    ok_coarse34 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (merge (merge ok_coarse35
    (merge ok_coarse36
    ok_coarse37 (by decide) (by decide)) (by decide) (by decide))
    (merge ok_coarse38
    (merge ok_coarse39
    ok_coarse40 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

def middleRows :=
  (rows 1 OddCoverSummary.middle0)

theorem middle_ok : Valid 1 209 69327 235200 middleRows :=
  ok_middle0

def ordinaryRows :=
  ((rows 2 OddCoverSummary.ordinary0) ++
  (rows 2 OddCoverSummary.ordinary1))

theorem ordinary_ok : Valid 2 1900 28994 235200 ordinaryRows :=
  (merge ok_ordinary0
    ok_ordinary1 (by decide) (by decide))

theorem hard_flag : hardKeys.all pendingBit = true := by decide +kernel
theorem middle_flag : middleList16.all pendingBit = true := by decide +kernel
end OddCoverSummary
#print axioms OddCoverSummary.coarse_ok
#print axioms OddCoverSummary.middle_ok
#print axioms OddCoverSummary.ordinary_ok
