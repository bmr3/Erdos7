import SummarySound16

namespace OddCoverSummary
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem ok_coarse1 : Valid 0 960 9521 20765 (rows 0 coarse1) :=
  block_ok 0 20765 960 9521 coarse1 (by decide +kernel) (by decide +kernel)

theorem ok_coarse5 : Valid 0 960 42032 49378 (rows 0 coarse5) :=
  block_ok 0 49378 960 42032 coarse5 (by decide +kernel) (by decide +kernel)

theorem ok_coarse9 : Valid 0 960 60794 67271 (rows 0 coarse9) :=
  block_ok 0 67271 960 60794 coarse9 (by decide +kernel) (by decide +kernel)

theorem ok_coarse13 : Valid 0 960 79997 87972 (rows 0 coarse13) :=
  block_ok 0 87972 960 79997 coarse13 (by decide +kernel) (by decide +kernel)

theorem ok_coarse17 : Valid 0 960 123134 126227 (rows 0 coarse17) :=
  block_ok 0 126227 960 123134 coarse17 (by decide +kernel) (by decide +kernel)

theorem ok_coarse21 : Valid 0 960 142716 145761 (rows 0 coarse21) :=
  block_ok 0 145761 960 142716 coarse21 (by decide +kernel) (by decide +kernel)

theorem ok_coarse25 : Valid 0 960 166397 169281 (rows 0 coarse25) :=
  block_ok 0 169281 960 166397 coarse25 (by decide +kernel) (by decide +kernel)

theorem ok_coarse29 : Valid 0 960 179299 186707 (rows 0 coarse29) :=
  block_ok 0 186707 960 179299 coarse29 (by decide +kernel) (by decide +kernel)

theorem ok_coarse33 : Valid 0 960 198662 202088 (rows 0 coarse33) :=
  block_ok 0 202088 960 198662 coarse33 (by decide +kernel) (by decide +kernel)

theorem ok_coarse37 : Valid 0 960 217778 221102 (rows 0 coarse37) :=
  block_ok 0 221102 960 217778 coarse37 (by decide +kernel) (by decide +kernel)

theorem ok_middle0 : Valid 1 209 69327 235200 (rows 1 middle0) :=
  block_ok 1 235200 209 69327 middle0 (by decide +kernel) (by decide +kernel)

end OddCoverSummary
