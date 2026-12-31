import Inner21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 44000

theorem rows110 : (((maps18.drop 110).take 5).all test) = true := by
  decide +kernel

theorem rows115 : (((maps18.drop 115).take 3).all test) = true := by
  decide +kernel

theorem rows118 : (((maps18.drop 118).take 1).all test) = true := by
  decide +kernel

theorem rows119 : (((maps18.drop 119).take 4).all test) = true := by
  decide +kernel

theorem rows123 : (((maps18.drop 123).take 1).all test) = true := by
  decide +kernel

theorem rows124 : (((maps18.drop 124).take 1).all test) = true := by
  decide +kernel

theorem rows125 : (((maps18.drop 125).take 2).all test) = true := by
  decide +kernel

theorem rows127 : (((maps18.drop 127).take 3).all test) = true := by
  decide +kernel

theorem rows130 : (((maps18.drop 130).take 3).all test) = true := by
  decide +kernel

theorem rows133 : (((maps18.drop 133).take 2).all test) = true := by
  decide +kernel

theorem rows135 : (((maps18.drop 135).take 1).all test) = true := by
  decide +kernel

theorem rows136 : (((maps18.drop 136).take 4).all test) = true := by
  decide +kernel

theorem rows140 : (((maps18.drop 140).take 6).all test) = true := by
  decide +kernel

theorem rows146 : (((maps18.drop 146).take 6).all test) = true := by
  decide +kernel

end OddCoverBatch21
