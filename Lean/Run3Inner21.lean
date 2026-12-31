import Inner21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 44000

theorem rows152 : (((maps18.drop 152).take 8).all test) = true := by
  decide +kernel

theorem rows160 : (((maps18.drop 160).take 5).all test) = true := by
  decide +kernel

theorem rows165 : (((maps18.drop 165).take 3).all test) = true := by
  decide +kernel

theorem rows168 : (((maps18.drop 168).take 6).all test) = true := by
  decide +kernel

theorem rows174 : (((maps18.drop 174).take 1).all test) = true := by
  decide +kernel

theorem rows175 : (((maps18.drop 175).take 2).all test) = true := by
  decide +kernel

theorem rows177 : (((maps18.drop 177).take 5).all test) = true := by
  decide +kernel

theorem rows182 : (((maps18.drop 182).take 1).all test) = true := by
  decide +kernel

theorem rows183 : (((maps18.drop 183).take 1).all test) = true := by
  decide +kernel

theorem rows184 : (((maps18.drop 184).take 4).all test) = true := by
  decide +kernel

theorem rows188 : (((maps18.drop 188).take 6).all test) = true := by
  decide +kernel

theorem rows194 : (((maps18.drop 194).take 5).all test) = true := by
  decide +kernel

theorem rows199 : (((maps18.drop 199).take 7).all test) = true := by
  decide +kernel

theorem rows206 : (((maps18.drop 206).take 1).all test) = true := by
  decide +kernel

theorem plain : plain19.all test = true := by decide +kernel

end OddCoverBatch21
