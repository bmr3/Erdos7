import RowTests21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 44000

theorem rowEval0 : (((maps18.drop 0).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval1 : (((maps18.drop 1).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval2 : (((maps18.drop 2).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval3 : (((maps18.drop 3).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval4 : (((maps18.drop 4).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval5 : (((maps18.drop 5).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval6 : (((maps18.drop 6).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval7 : (((maps18.drop 7).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval8 : (((maps18.drop 8).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval9 : (((maps18.drop 9).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval10 : (((maps18.drop 10).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval11 : (((maps18.drop 11).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval13 : (((maps18.drop 13).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval15 : (((maps18.drop 15).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval17 : (((maps18.drop 17).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval19 : (((maps18.drop 19).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval21 : (((maps18.drop 21).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval22 : (((maps18.drop 22).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval24 : (((maps18.drop 24).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval26 : (((maps18.drop 26).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval27 : (((maps18.drop 27).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval28 : (((maps18.drop 28).take 2).all rowPair) = true := by
  decide +kernel

theorem rowEval30 : (((maps18.drop 30).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval31 : (((maps18.drop 31).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval32 : (((maps18.drop 32).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval33 : (((maps18.drop 33).take 1).all rowPair) = true := by
  decide +kernel

theorem rowEval34 : (((maps18.drop 34).take 1).all rowPair) = true := by
  decide +kernel

end OddCoverBatch21
