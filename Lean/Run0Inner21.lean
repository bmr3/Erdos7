import Inner21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 44000

theorem rows0 : (((maps18.drop 0).take 2).all test) = true := by
  decide +kernel

theorem rows2 : (((maps18.drop 2).take 4).all test) = true := by
  decide +kernel

theorem rows6 : (((maps18.drop 6).take 5).all test) = true := by
  decide +kernel

theorem rows11 : (((maps18.drop 11).take 7).all test) = true := by
  decide +kernel

theorem rows18 : (((maps18.drop 18).take 4).all test) = true := by
  decide +kernel

theorem rows22 : (((maps18.drop 22).take 5).all test) = true := by
  decide +kernel

theorem rows27 : (((maps18.drop 27).take 5).all test) = true := by
  decide +kernel

theorem rows32 : (((maps18.drop 32).take 4).all test) = true := by
  decide +kernel

theorem rows36 : (((maps18.drop 36).take 5).all test) = true := by
  decide +kernel

theorem rows41 : (((maps18.drop 41).take 3).all test) = true := by
  decide +kernel

theorem rows44 : (((maps18.drop 44).take 4).all test) = true := by
  decide +kernel

theorem rows48 : (((maps18.drop 48).take 8).all test) = true := by
  decide +kernel

theorem rows56 : (((maps18.drop 56).take 4).all test) = true := by
  decide +kernel

end OddCoverBatch21
