import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem g1419 : (checkRows 1419 && checkCols 1419) = true := by decide +kernel
private theorem g1417 : (checkRows 1417 && checkCols 1417) = true := by decide +kernel
private theorem g1415 : (checkRows 1415 && checkCols 1415) = true := by decide +kernel
def chunk324 : List Nat := [1419, 1417, 1415]
theorem pass324 : chunk324.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk324, List.all_cons, List.all_nil, g1419, g1417, g1415, Bool.and_true]

private theorem g1408 : (checkRows 1408 && checkCols 1408) = true := by decide +kernel
private theorem g1402 : (checkRows 1402 && checkCols 1402) = true := by decide +kernel
private theorem g1400 : (checkRows 1400 && checkCols 1400) = true := by decide +kernel
def chunk327 : List Nat := [1408, 1402, 1400]
theorem pass327 : chunk327.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk327, List.all_cons, List.all_nil, g1408, g1402, g1400, Bool.and_true]

private theorem g1257 : (checkRows 1257 && checkCols 1257) = true := by decide +kernel
private theorem g1255 : (checkRows 1255 && checkCols 1255) = true := by decide +kernel
private theorem g1251 : (checkRows 1251 && checkCols 1251) = true := by decide +kernel
def chunk330 : List Nat := [1257, 1255, 1251]
theorem pass330 : chunk330.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk330, List.all_cons, List.all_nil, g1257, g1255, g1251, Bool.and_true]

private theorem g1249 : (checkRows 1249 && checkCols 1249) = true := by decide +kernel
private theorem g1246 : (checkRows 1246 && checkCols 1246) = true := by decide +kernel
private theorem g1240 : (checkRows 1240 && checkCols 1240) = true := by decide +kernel
def chunk333 : List Nat := [1249, 1246, 1240]
theorem pass333 : chunk333.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk333, List.all_cons, List.all_nil, g1249, g1246, g1240, Bool.and_true]

private theorem g1234 : (checkRows 1234 && checkCols 1234) = true := by decide +kernel
private theorem g1232 : (checkRows 1232 && checkCols 1232) = true := by decide +kernel
private theorem g1201 : (checkRows 1201 && checkCols 1201) = true := by decide +kernel
def chunk336 : List Nat := [1234, 1232, 1201]
theorem pass336 : chunk336.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk336, List.all_cons, List.all_nil, g1234, g1232, g1201, Bool.and_true]

private theorem g1199 : (checkRows 1199 && checkCols 1199) = true := by decide +kernel
private theorem g1195 : (checkRows 1195 && checkCols 1195) = true := by decide +kernel
private theorem g1193 : (checkRows 1193 && checkCols 1193) = true := by decide +kernel
def chunk339 : List Nat := [1199, 1195, 1193]
theorem pass339 : chunk339.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk339, List.all_cons, List.all_nil, g1199, g1195, g1193, Bool.and_true]

private theorem g1191 : (checkRows 1191 && checkCols 1191) = true := by decide +kernel
private theorem g1184 : (checkRows 1184 && checkCols 1184) = true := by decide +kernel
private theorem g1179 : (checkRows 1179 && checkCols 1179) = true := by decide +kernel
def chunk342 : List Nat := [1191, 1184, 1179]
theorem pass342 : chunk342.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk342, List.all_cons, List.all_nil, g1191, g1184, g1179, Bool.and_true]

private theorem g1176 : (checkRows 1176 && checkCols 1176) = true := by decide +kernel
private theorem g1145 : (checkRows 1145 && checkCols 1145) = true := by decide +kernel
private theorem g1143 : (checkRows 1143 && checkCols 1143) = true := by decide +kernel
def chunk345 : List Nat := [1176, 1145, 1143]
theorem pass345 : chunk345.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk345, List.all_cons, List.all_nil, g1176, g1145, g1143, Bool.and_true]

private theorem g1139 : (checkRows 1139 && checkCols 1139) = true := by decide +kernel
private theorem g1137 : (checkRows 1137 && checkCols 1137) = true := by decide +kernel
private theorem g1135 : (checkRows 1135 && checkCols 1135) = true := by decide +kernel
def chunk348 : List Nat := [1139, 1137, 1135]
theorem pass348 : chunk348.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk348, List.all_cons, List.all_nil, g1139, g1137, g1135, Bool.and_true]

private theorem g1128 : (checkRows 1128 && checkCols 1128) = true := by decide +kernel
private theorem g1123 : (checkRows 1123 && checkCols 1123) = true := by decide +kernel
private theorem g1120 : (checkRows 1120 && checkCols 1120) = true := by decide +kernel
def chunk351 : List Nat := [1128, 1123, 1120]
theorem pass351 : chunk351.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk351, List.all_cons, List.all_nil, g1128, g1123, g1120, Bool.and_true]

private theorem g1049 : (checkRows 1049 && checkCols 1049) = true := by decide +kernel
private theorem g1047 : (checkRows 1047 && checkCols 1047) = true := by decide +kernel
private theorem g1045 : (checkRows 1045 && checkCols 1045) = true := by decide +kernel
def chunk354 : List Nat := [1049, 1047, 1045]
theorem pass354 : chunk354.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk354, List.all_cons, List.all_nil, g1049, g1047, g1045, Bool.and_true]

private theorem g1043 : (checkRows 1043 && checkCols 1043) = true := by decide +kernel
private theorem g1040 : (checkRows 1040 && checkCols 1040) = true := by decide +kernel
private theorem g1039 : (checkRows 1039 && checkCols 1039) = true := by decide +kernel
def chunk357 : List Nat := [1043, 1040, 1039]
theorem pass357 : chunk357.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk357, List.all_cons, List.all_nil, g1043, g1040, g1039, Bool.and_true]

end OddCoverEdge23
