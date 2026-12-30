import SummarySound16

namespace OddCoverSummary
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem ok_coarse0 : Valid 0 960 0 9521 (rows 0 coarse0) :=
  block_ok 0 9521 960 0 coarse0 (by decide +kernel) (by decide +kernel)

theorem ok_coarse4 : Valid 0 960 40424 42032 (rows 0 coarse4) :=
  block_ok 0 42032 960 40424 coarse4 (by decide +kernel) (by decide +kernel)

theorem ok_coarse8 : Valid 0 960 53830 60794 (rows 0 coarse8) :=
  block_ok 0 60794 960 53830 coarse8 (by decide +kernel) (by decide +kernel)

theorem ok_coarse12 : Valid 0 960 72624 79997 (rows 0 coarse12) :=
  block_ok 0 79997 960 72624 coarse12 (by decide +kernel) (by decide +kernel)

theorem ok_coarse16 : Valid 0 960 119566 123134 (rows 0 coarse16) :=
  block_ok 0 123134 960 119566 coarse16 (by decide +kernel) (by decide +kernel)

theorem ok_coarse20 : Valid 0 960 139302 142716 (rows 0 coarse20) :=
  block_ok 0 142716 960 139302 coarse20 (by decide +kernel) (by decide +kernel)

theorem ok_coarse24 : Valid 0 960 159134 166397 (rows 0 coarse24) :=
  block_ok 0 166397 960 159134 coarse24 (by decide +kernel) (by decide +kernel)

theorem ok_coarse28 : Valid 0 960 177724 179299 (rows 0 coarse28) :=
  block_ok 0 179299 960 177724 coarse28 (by decide +kernel) (by decide +kernel)

theorem ok_coarse32 : Valid 0 960 196193 198662 (rows 0 coarse32) :=
  block_ok 0 198662 960 196193 coarse32 (by decide +kernel) (by decide +kernel)

theorem ok_coarse36 : Valid 0 960 206568 217778 (rows 0 coarse36) :=
  block_ok 0 217778 960 206568 coarse36 (by decide +kernel) (by decide +kernel)

theorem ok_coarse40 : Valid 0 186 226058 235200 (rows 0 coarse40) :=
  block_ok 0 235200 186 226058 coarse40 (by decide +kernel) (by decide +kernel)

end OddCoverSummary
