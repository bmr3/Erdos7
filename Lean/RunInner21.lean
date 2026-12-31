import Run0Inner21
import Run1Inner21
import Run2Inner21
import Run3Inner21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 44000


lemma part {l : List (ℕ × ℕ)} (i m : ℕ) (h : ((l.drop i).take m).all test = true)
    (t : (l.drop (i+m)).all test = true) : (l.drop i).all test = true := by
  rw [← List.take_append_drop m (l.drop i),List.all_append,h,List.drop_drop,t]
  rfl

theorem mapped : maps18.all test = true := by
  change (maps18.drop 0).all test = true
  apply part 0 2 rows0
  apply part 2 4 rows2
  apply part 6 5 rows6
  apply part 11 7 rows11
  apply part 18 4 rows18
  apply part 22 5 rows22
  apply part 27 5 rows27
  apply part 32 4 rows32
  apply part 36 5 rows36
  apply part 41 3 rows41
  apply part 44 4 rows44
  apply part 48 8 rows48
  apply part 56 4 rows56
  apply part 60 6 rows60
  apply part 66 4 rows66
  apply part 70 3 rows70
  apply part 73 2 rows73
  apply part 75 5 rows75
  apply part 80 3 rows80
  apply part 83 2 rows83
  apply part 85 5 rows85
  apply part 90 1 rows90
  apply part 91 1 rows91
  apply part 92 2 rows92
  apply part 94 1 rows94
  apply part 95 7 rows95
  apply part 102 3 rows102
  apply part 105 5 rows105
  apply part 110 5 rows110
  apply part 115 3 rows115
  apply part 118 1 rows118
  apply part 119 4 rows119
  apply part 123 1 rows123
  apply part 124 1 rows124
  apply part 125 2 rows125
  apply part 127 3 rows127
  apply part 130 3 rows130
  apply part 133 2 rows133
  apply part 135 1 rows135
  apply part 136 4 rows136
  apply part 140 6 rows140
  apply part 146 6 rows146
  apply part 152 8 rows152
  apply part 160 5 rows160
  apply part 165 3 rows165
  apply part 168 6 rows168
  apply part 174 1 rows174
  apply part 175 2 rows175
  apply part 177 5 rows177
  apply part 182 1 rows182
  apply part 183 1 rows183
  apply part 184 4 rows184
  apply part 188 6 rows188
  apply part 194 5 rows194
  apply part 199 7 rows199
  apply part 206 1 rows206
  decide +kernel

end OddCoverBatch21
#print axioms OddCoverBatch21.mapped
#print axioms OddCoverBatch21.plain
