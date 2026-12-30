import SummarySound16

namespace OddCoverSummary
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem ok_coarse2 : Valid 0 960 20765 32434 (rows 0 coarse2) :=
  block_ok 0 32434 960 20765 coarse2 (by decide +kernel) (by decide +kernel)

theorem ok_coarse6 : Valid 0 960 49378 52363 (rows 0 coarse6) :=
  block_ok 0 52363 960 49378 coarse6 (by decide +kernel) (by decide +kernel)

theorem ok_coarse10 : Valid 0 960 67271 69497 (rows 0 coarse10) :=
  block_ok 0 69497 960 67271 coarse10 (by decide +kernel) (by decide +kernel)

theorem ok_coarse14 : Valid 0 960 87972 106405 (rows 0 coarse14) :=
  block_ok 0 106405 960 87972 coarse14 (by decide +kernel) (by decide +kernel)

theorem ok_coarse18 : Valid 0 960 126227 128029 (rows 0 coarse18) :=
  block_ok 0 128029 960 126227 coarse18 (by decide +kernel) (by decide +kernel)

theorem ok_coarse22 : Valid 0 960 145761 147798 (rows 0 coarse22) :=
  block_ok 0 147798 960 145761 coarse22 (by decide +kernel) (by decide +kernel)

theorem ok_coarse26 : Valid 0 960 169281 171080 (rows 0 coarse26) :=
  block_ok 0 171080 960 169281 coarse26 (by decide +kernel) (by decide +kernel)

theorem ok_coarse30 : Valid 0 960 186707 189791 (rows 0 coarse30) :=
  block_ok 0 189791 960 186707 coarse30 (by decide +kernel) (by decide +kernel)

theorem ok_coarse34 : Valid 0 960 202088 204988 (rows 0 coarse34) :=
  block_ok 0 204988 960 202088 coarse34 (by decide +kernel) (by decide +kernel)

theorem ok_coarse38 : Valid 0 960 221102 224074 (rows 0 coarse38) :=
  block_ok 0 224074 960 221102 coarse38 (by decide +kernel) (by decide +kernel)

theorem ok_ordinary0 : Valid 2 960 28994 146683 (rows 2 ordinary0) :=
  block_ok 2 146683 960 28994 ordinary0 (by decide +kernel) (by decide +kernel)

end OddCoverSummary
