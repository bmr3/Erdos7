import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem g688 : (checkRows 688 && checkCols 688) = true := by decide +kernel
private theorem g686 : (checkRows 686 && checkCols 686) = true := by decide +kernel
private theorem g682 : (checkRows 682 && checkCols 682) = true := by decide +kernel
def chunk432 : List Nat := [688, 686, 682]
theorem pass432 : chunk432.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk432, List.all_cons, List.all_nil, g688, g686, g682, Bool.and_true]

private theorem g680 : (checkRows 680 && checkCols 680) = true := by decide +kernel
private theorem g678 : (checkRows 678 && checkCols 678) = true := by decide +kernel
private theorem g674 : (checkRows 674 && checkCols 674) = true := by decide +kernel
def chunk435 : List Nat := [680, 678, 674]
theorem pass435 : chunk435.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk435, List.all_cons, List.all_nil, g680, g678, g674, Bool.and_true]

private theorem g672 : (checkRows 672 && checkCols 672) = true := by decide +kernel
private theorem g600 : (checkRows 600 && checkCols 600) = true := by decide +kernel
private theorem g599 : (checkRows 599 && checkCols 599) = true := by decide +kernel
def chunk438 : List Nat := [672, 600, 599]
theorem pass438 : chunk438.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk438, List.all_cons, List.all_nil, g672, g600, g599, Bool.and_true]

private theorem g596 : (checkRows 596 && checkCols 596) = true := by decide +kernel
private theorem g594 : (checkRows 594 && checkCols 594) = true := by decide +kernel
private theorem g592 : (checkRows 592 && checkCols 592) = true := by decide +kernel
def chunk441 : List Nat := [596, 594, 592]
theorem pass441 : chunk441.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk441, List.all_cons, List.all_nil, g596, g594, g592, Bool.and_true]

private theorem g590 : (checkRows 590 && checkCols 590) = true := by decide +kernel
private theorem g588 : (checkRows 588 && checkCols 588) = true := by decide +kernel
private theorem g584 : (checkRows 584 && checkCols 584) = true := by decide +kernel
def chunk444 : List Nat := [590, 588, 584]
theorem pass444 : chunk444.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk444, List.all_cons, List.all_nil, g590, g588, g584, Bool.and_true]

private theorem g582 : (checkRows 582 && checkCols 582) = true := by decide +kernel
private theorem g580 : (checkRows 580 && checkCols 580) = true := by decide +kernel
private theorem g576 : (checkRows 576 && checkCols 576) = true := by decide +kernel
def chunk447 : List Nat := [582, 580, 576]
theorem pass447 : chunk447.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk447, List.all_cons, List.all_nil, g582, g580, g576, Bool.and_true]

private theorem g574 : (checkRows 574 && checkCols 574) = true := by decide +kernel
private theorem g570 : (checkRows 570 && checkCols 570) = true := by decide +kernel
private theorem g568 : (checkRows 568 && checkCols 568) = true := by decide +kernel
def chunk450 : List Nat := [574, 570, 568]
theorem pass450 : chunk450.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk450, List.all_cons, List.all_nil, g574, g570, g568, Bool.and_true]

private theorem g566 : (checkRows 566 && checkCols 566) = true := by decide +kernel
private theorem g562 : (checkRows 562 && checkCols 562) = true := by decide +kernel
private theorem g560 : (checkRows 560 && checkCols 560) = true := by decide +kernel
def chunk453 : List Nat := [566, 562, 560]
theorem pass453 : chunk453.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk453, List.all_cons, List.all_nil, g566, g562, g560, Bool.and_true]

private theorem g473 : (checkRows 473 && checkCols 473) = true := by decide +kernel
private theorem g471 : (checkRows 471 && checkCols 471) = true := by decide +kernel
private theorem g469 : (checkRows 469 && checkCols 469) = true := by decide +kernel
def chunk456 : List Nat := [473, 471, 469]
theorem pass456 : chunk456.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk456, List.all_cons, List.all_nil, g473, g471, g469, Bool.and_true]

private theorem g464 : (checkRows 464 && checkCols 464) = true := by decide +kernel
private theorem g463 : (checkRows 463 && checkCols 463) = true := by decide +kernel
private theorem g457 : (checkRows 457 && checkCols 457) = true := by decide +kernel
def chunk459 : List Nat := [464, 463, 457]
theorem pass459 : chunk459.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk459, List.all_cons, List.all_nil, g464, g463, g457, Bool.and_true]

private theorem g455 : (checkRows 455 && checkCols 455) = true := by decide +kernel
private theorem g448 : (checkRows 448 && checkCols 448) = true := by decide +kernel
private theorem g417 : (checkRows 417 && checkCols 417) = true := by decide +kernel
def chunk462 : List Nat := [455, 448, 417]
theorem pass462 : chunk462.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk462, List.all_cons, List.all_nil, g455, g448, g417, Bool.and_true]

private theorem g415 : (checkRows 415 && checkCols 415) = true := by decide +kernel
private theorem g413 : (checkRows 413 && checkCols 413) = true := by decide +kernel
private theorem g408 : (checkRows 408 && checkCols 408) = true := by decide +kernel
def chunk465 : List Nat := [415, 413, 408]
theorem pass465 : chunk465.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk465, List.all_cons, List.all_nil, g415, g413, g408, Bool.and_true]

end OddCoverEdge23
