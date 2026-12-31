import RowRun0Step21
import RowRun1Step21
import RowRun2Step21
import RowRun3Step21
import RowRun4Step21
import RowRun5Step21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 44000


lemma rowPart {l : List (ℕ × ℕ)} (i m : ℕ) (h : ((l.drop i).take m).all rowPair = true)
    (t : (l.drop (i+m)).all rowPair = true) : (l.drop i).all rowPair = true := by
  rw [← List.take_append_drop m (l.drop i),List.all_append,h,List.drop_drop,t]
  rfl

theorem rowMapped : maps18.all rowPair = true := by
  change (maps18.drop 0).all rowPair = true
  apply rowPart 0 1 rowEval0
  apply rowPart 1 1 rowEval1
  apply rowPart 2 1 rowEval2
  apply rowPart 3 1 rowEval3
  apply rowPart 4 1 rowEval4
  apply rowPart 5 1 rowEval5
  apply rowPart 6 1 rowEval6
  apply rowPart 7 1 rowEval7
  apply rowPart 8 1 rowEval8
  apply rowPart 9 1 rowEval9
  apply rowPart 10 1 rowEval10
  apply rowPart 11 2 rowEval11
  apply rowPart 13 2 rowEval13
  apply rowPart 15 2 rowEval15
  apply rowPart 17 2 rowEval17
  apply rowPart 19 2 rowEval19
  apply rowPart 21 1 rowEval21
  apply rowPart 22 2 rowEval22
  apply rowPart 24 2 rowEval24
  apply rowPart 26 1 rowEval26
  apply rowPart 27 1 rowEval27
  apply rowPart 28 2 rowEval28
  apply rowPart 30 1 rowEval30
  apply rowPart 31 1 rowEval31
  apply rowPart 32 1 rowEval32
  apply rowPart 33 1 rowEval33
  apply rowPart 34 1 rowEval34
  apply rowPart 35 2 rowEval35
  apply rowPart 37 2 rowEval37
  apply rowPart 39 2 rowEval39
  apply rowPart 41 1 rowEval41
  apply rowPart 42 2 rowEval42
  apply rowPart 44 1 rowEval44
  apply rowPart 45 2 rowEval45
  apply rowPart 47 2 rowEval47
  apply rowPart 49 2 rowEval49
  apply rowPart 51 2 rowEval51
  apply rowPart 53 2 rowEval53
  apply rowPart 55 1 rowEval55
  apply rowPart 56 1 rowEval56
  apply rowPart 57 2 rowEval57
  apply rowPart 59 2 rowEval59
  apply rowPart 61 2 rowEval61
  apply rowPart 63 2 rowEval63
  apply rowPart 65 1 rowEval65
  apply rowPart 66 1 rowEval66
  apply rowPart 67 2 rowEval67
  apply rowPart 69 2 rowEval69
  apply rowPart 71 1 rowEval71
  apply rowPart 72 1 rowEval72
  apply rowPart 73 1 rowEval73
  apply rowPart 74 1 rowEval74
  apply rowPart 75 1 rowEval75
  apply rowPart 76 1 rowEval76
  apply rowPart 77 1 rowEval77
  apply rowPart 78 1 rowEval78
  apply rowPart 79 1 rowEval79
  apply rowPart 80 1 rowEval80
  apply rowPart 81 1 rowEval81
  apply rowPart 82 1 rowEval82
  apply rowPart 83 1 rowEval83
  apply rowPart 84 1 rowEval84
  apply rowPart 85 2 rowEval85
  apply rowPart 87 1 rowEval87
  apply rowPart 88 1 rowEval88
  apply rowPart 89 1 rowEval89
  apply rowPart 90 1 rowEval90
  apply rowPart 91 1 rowEval91
  apply rowPart 92 2 rowEval92
  apply rowPart 94 1 rowEval94
  apply rowPart 95 2 rowEval95
  apply rowPart 97 2 rowEval97
  apply rowPart 99 2 rowEval99
  apply rowPart 101 2 rowEval101
  apply rowPart 103 1 rowEval103
  apply rowPart 104 2 rowEval104
  apply rowPart 106 1 rowEval106
  apply rowPart 107 2 rowEval107
  apply rowPart 109 2 rowEval109
  apply rowPart 111 2 rowEval111
  apply rowPart 113 2 rowEval113
  apply rowPart 115 1 rowEval115
  apply rowPart 116 2 rowEval116
  apply rowPart 118 1 rowEval118
  apply rowPart 119 2 rowEval119
  apply rowPart 121 2 rowEval121
  apply rowPart 123 1 rowEval123
  apply rowPart 124 1 rowEval124
  apply rowPart 125 1 rowEval125
  apply rowPart 126 1 rowEval126
  apply rowPart 127 1 rowEval127
  apply rowPart 128 2 rowEval128
  apply rowPart 130 1 rowEval130
  apply rowPart 131 1 rowEval131
  apply rowPart 132 1 rowEval132
  apply rowPart 133 1 rowEval133
  apply rowPart 134 1 rowEval134
  apply rowPart 135 1 rowEval135
  apply rowPart 136 1 rowEval136
  apply rowPart 137 1 rowEval137
  apply rowPart 138 1 rowEval138
  apply rowPart 139 1 rowEval139
  apply rowPart 140 1 rowEval140
  apply rowPart 141 2 rowEval141
  apply rowPart 143 1 rowEval143
  apply rowPart 144 2 rowEval144
  apply rowPart 146 1 rowEval146
  apply rowPart 147 1 rowEval147
  apply rowPart 148 2 rowEval148
  apply rowPart 150 2 rowEval150
  apply rowPart 152 2 rowEval152
  apply rowPart 154 2 rowEval154
  apply rowPart 156 2 rowEval156
  apply rowPart 158 2 rowEval158
  apply rowPart 160 2 rowEval160
  apply rowPart 162 2 rowEval162
  apply rowPart 164 1 rowEval164
  apply rowPart 165 1 rowEval165
  apply rowPart 166 1 rowEval166
  apply rowPart 167 1 rowEval167
  apply rowPart 168 1 rowEval168
  apply rowPart 169 2 rowEval169
  apply rowPart 171 1 rowEval171
  apply rowPart 172 2 rowEval172
  apply rowPart 174 1 rowEval174
  apply rowPart 175 1 rowEval175
  apply rowPart 176 1 rowEval176
  apply rowPart 177 1 rowEval177
  apply rowPart 178 1 rowEval178
  apply rowPart 179 1 rowEval179
  apply rowPart 180 1 rowEval180
  apply rowPart 181 1 rowEval181
  apply rowPart 182 1 rowEval182
  apply rowPart 183 1 rowEval183
  apply rowPart 184 1 rowEval184
  apply rowPart 185 1 rowEval185
  apply rowPart 186 2 rowEval186
  apply rowPart 188 1 rowEval188
  apply rowPart 189 2 rowEval189
  apply rowPart 191 2 rowEval191
  apply rowPart 193 2 rowEval193
  apply rowPart 195 1 rowEval195
  apply rowPart 196 1 rowEval196
  apply rowPart 197 1 rowEval197
  apply rowPart 198 2 rowEval198
  apply rowPart 200 1 rowEval200
  apply rowPart 201 1 rowEval201
  apply rowPart 202 2 rowEval202
  apply rowPart 204 2 rowEval204
  apply rowPart 206 1 rowEval206
  decide +kernel

theorem rowPlain : plain19.all rowPair = true := by
  change (plain19.drop 0).all rowPair = true
  apply rowPart 0 1 pp0
  apply rowPart 1 1 pp1
  apply rowPart 2 1 pp2
  apply rowPart 3 1 pp3
  apply rowPart 4 1 pp4
  apply rowPart 5 1 pp5
  decide +kernel

end OddCoverBatch21
#print axioms OddCoverBatch21.rowMapped
#print axioms OddCoverBatch21.rowPlain
