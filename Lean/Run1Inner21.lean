import Inner21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 44000

theorem rows60 : (((maps18.drop 60).take 6).all test) = true := by
  decide +kernel

theorem rows66 : (((maps18.drop 66).take 4).all test) = true := by
  decide +kernel

theorem rows70 : (((maps18.drop 70).take 3).all test) = true := by
  decide +kernel

theorem rows73 : (((maps18.drop 73).take 2).all test) = true := by
  decide +kernel

theorem rows75 : (((maps18.drop 75).take 5).all test) = true := by
  decide +kernel

theorem rows80 : (((maps18.drop 80).take 3).all test) = true := by
  decide +kernel

theorem rows83 : (((maps18.drop 83).take 2).all test) = true := by
  decide +kernel

theorem rows85 : (((maps18.drop 85).take 5).all test) = true := by
  decide +kernel

theorem rows90 : (((maps18.drop 90).take 1).all test) = true := by
  decide +kernel

theorem rows91 : (((maps18.drop 91).take 1).all test) = true := by
  decide +kernel

theorem rows92 : (((maps18.drop 92).take 2).all test) = true := by
  decide +kernel

theorem rows94 : (((maps18.drop 94).take 1).all test) = true := by
  decide +kernel

theorem rows95 : (((maps18.drop 95).take 7).all test) = true := by
  decide +kernel

theorem rows102 : (((maps18.drop 102).take 3).all test) = true := by
  decide +kernel

theorem rows105 : (((maps18.drop 105).take 5).all test) = true := by
  decide +kernel

end OddCoverBatch21
