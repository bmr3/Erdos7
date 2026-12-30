import SummarySound16

namespace OddCoverSummary
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem ok_coarse3 : Valid 0 960 32434 40424 (rows 0 coarse3) :=
  block_ok 0 40424 960 32434 coarse3 (by decide +kernel) (by decide +kernel)

theorem ok_coarse7 : Valid 0 960 52363 53830 (rows 0 coarse7) :=
  block_ok 0 53830 960 52363 coarse7 (by decide +kernel) (by decide +kernel)

theorem ok_coarse11 : Valid 0 960 69497 72624 (rows 0 coarse11) :=
  block_ok 0 72624 960 69497 coarse11 (by decide +kernel) (by decide +kernel)

theorem ok_coarse15 : Valid 0 960 106405 119566 (rows 0 coarse15) :=
  block_ok 0 119566 960 106405 coarse15 (by decide +kernel) (by decide +kernel)

theorem ok_coarse19 : Valid 0 960 128029 139302 (rows 0 coarse19) :=
  block_ok 0 139302 960 128029 coarse19 (by decide +kernel) (by decide +kernel)

theorem ok_coarse23 : Valid 0 960 147798 159134 (rows 0 coarse23) :=
  block_ok 0 159134 960 147798 coarse23 (by decide +kernel) (by decide +kernel)

theorem ok_coarse27 : Valid 0 960 171080 177724 (rows 0 coarse27) :=
  block_ok 0 177724 960 171080 coarse27 (by decide +kernel) (by decide +kernel)

theorem ok_coarse31 : Valid 0 960 189791 196193 (rows 0 coarse31) :=
  block_ok 0 196193 960 189791 coarse31 (by decide +kernel) (by decide +kernel)

theorem ok_coarse35 : Valid 0 960 204988 206568 (rows 0 coarse35) :=
  block_ok 0 206568 960 204988 coarse35 (by decide +kernel) (by decide +kernel)

theorem ok_coarse39 : Valid 0 960 224074 226058 (rows 0 coarse39) :=
  block_ok 0 226058 960 224074 coarse39 (by decide +kernel) (by decide +kernel)

theorem ok_ordinary1 : Valid 2 940 146683 235200 (rows 2 ordinary1) :=
  block_ok 2 235200 940 146683 ordinary1 (by decide +kernel) (by decide +kernel)

end OddCoverSummary
