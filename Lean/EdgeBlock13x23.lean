import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem g407 : (checkRows 407 && checkCols 407) = true := by decide +kernel
private theorem g401 : (checkRows 401 && checkCols 401) = true := by decide +kernel
private theorem g398 : (checkRows 398 && checkCols 398) = true := by decide +kernel
def chunk468 : List Nat := [407, 401, 398]
theorem pass468 : chunk468.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk468, List.all_cons, List.all_nil, g407, g401, g398, Bool.and_true]

private theorem g392 : (checkRows 392 && checkCols 392) = true := by decide +kernel
private theorem g305 : (checkRows 305 && checkCols 305) = true := by decide +kernel
private theorem g303 : (checkRows 303 && checkCols 303) = true := by decide +kernel
def chunk471 : List Nat := [392, 305, 303]
theorem pass471 : chunk471.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk471, List.all_cons, List.all_nil, g392, g305, g303, Bool.and_true]

private theorem g300 : (checkRows 300 && checkCols 300) = true := by decide +kernel
private theorem g296 : (checkRows 296 && checkCols 296) = true := by decide +kernel
private theorem g294 : (checkRows 294 && checkCols 294) = true := by decide +kernel
def chunk474 : List Nat := [300, 296, 294]
theorem pass474 : chunk474.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk474, List.all_cons, List.all_nil, g300, g296, g294, Bool.and_true]

private theorem g288 : (checkRows 288 && checkCols 288) = true := by decide +kernel
private theorem g286 : (checkRows 286 && checkCols 286) = true := by decide +kernel
private theorem g280 : (checkRows 280 && checkCols 280) = true := by decide +kernel
def chunk477 : List Nat := [288, 286, 280]
theorem pass477 : chunk477.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk477, List.all_cons, List.all_nil, g288, g286, g280, Bool.and_true]

private theorem g192 : (checkRows 192 && checkCols 192) = true := by decide +kernel
private theorem g190 : (checkRows 190 && checkCols 190) = true := by decide +kernel
private theorem g188 : (checkRows 188 && checkCols 188) = true := by decide +kernel
def chunk480 : List Nat := [192, 190, 188]
theorem pass480 : chunk480.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk480, List.all_cons, List.all_nil, g192, g190, g188, Bool.and_true]

private theorem g184 : (checkRows 184 && checkCols 184) = true := by decide +kernel
private theorem g182 : (checkRows 182 && checkCols 182) = true := by decide +kernel
private theorem g176 : (checkRows 176 && checkCols 176) = true := by decide +kernel
def chunk483 : List Nat := [184, 182, 176]
theorem pass483 : chunk483.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk483, List.all_cons, List.all_nil, g184, g182, g176, Bool.and_true]

private theorem g174 : (checkRows 174 && checkCols 174) = true := by decide +kernel
private theorem g168 : (checkRows 168 && checkCols 168) = true := by decide +kernel
private theorem g136 : (checkRows 136 && checkCols 136) = true := by decide +kernel
def chunk486 : List Nat := [174, 168, 136]
theorem pass486 : chunk486.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk486, List.all_cons, List.all_nil, g174, g168, g136, Bool.and_true]

private theorem g134 : (checkRows 134 && checkCols 134) = true := by decide +kernel
private theorem g132 : (checkRows 132 && checkCols 132) = true := by decide +kernel
private theorem g128 : (checkRows 128 && checkCols 128) = true := by decide +kernel
def chunk489 : List Nat := [134, 132, 128]
theorem pass489 : chunk489.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk489, List.all_cons, List.all_nil, g134, g132, g128, Bool.and_true]

private theorem g126 : (checkRows 126 && checkCols 126) = true := by decide +kernel
private theorem g120 : (checkRows 120 && checkCols 120) = true := by decide +kernel
private theorem g118 : (checkRows 118 && checkCols 118) = true := by decide +kernel
def chunk492 : List Nat := [126, 120, 118]
theorem pass492 : chunk492.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk492, List.all_cons, List.all_nil, g126, g120, g118, Bool.and_true]

private theorem g112 : (checkRows 112 && checkCols 112) = true := by decide +kernel
private theorem g24 : (checkRows 24 && checkCols 24) = true := by decide +kernel
private theorem g23 : (checkRows 23 && checkCols 23) = true := by decide +kernel
def chunk495 : List Nat := [112, 24, 23]
theorem pass495 : chunk495.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk495, List.all_cons, List.all_nil, g112, g24, g23, Bool.and_true]

private theorem g20 : (checkRows 20 && checkCols 20) = true := by decide +kernel
private theorem g16 : (checkRows 16 && checkCols 16) = true := by decide +kernel
private theorem g14 : (checkRows 14 && checkCols 14) = true := by decide +kernel
def chunk498 : List Nat := [20, 16, 14]
theorem pass498 : chunk498.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk498, List.all_cons, List.all_nil, g20, g16, g14, Bool.and_true]

private theorem g8 : (checkRows 8 && checkCols 8) = true := by decide +kernel
private theorem g6 : (checkRows 6 && checkCols 6) = true := by decide +kernel
private theorem g0 : (checkRows 0 && checkCols 0) = true := by decide +kernel
def chunk501 : List Nat := [8, 6, 0]
theorem pass501 : chunk501.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk501, List.all_cons, List.all_nil, g8, g6, g0, Bool.and_true]

end OddCoverEdge23
