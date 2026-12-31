import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem g862 : (checkRows 862 && checkCols 862) = true := by decide +kernel
private theorem g860 : (checkRows 860 && checkCols 860) = true := by decide +kernel
private theorem g856 : (checkRows 856 && checkCols 856) = true := by decide +kernel
def chunk396 : List Nat := [862, 860, 856]
theorem pass396 : chunk396.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk396, List.all_cons, List.all_nil, g862, g860, g856, Bool.and_true]

private theorem g854 : (checkRows 854 && checkCols 854) = true := by decide +kernel
private theorem g850 : (checkRows 850 && checkCols 850) = true := by decide +kernel
private theorem g848 : (checkRows 848 && checkCols 848) = true := by decide +kernel
def chunk399 : List Nat := [854, 850, 848]
theorem pass399 : chunk399.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk399, List.all_cons, List.all_nil, g854, g850, g848, Bool.and_true]

private theorem g846 : (checkRows 846 && checkCols 846) = true := by decide +kernel
private theorem g842 : (checkRows 842 && checkCols 842) = true := by decide +kernel
private theorem g840 : (checkRows 840 && checkCols 840) = true := by decide +kernel
def chunk402 : List Nat := [846, 842, 840]
theorem pass402 : chunk402.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk402, List.all_cons, List.all_nil, g846, g842, g840, Bool.and_true]

private theorem g768 : (checkRows 768 && checkCols 768) = true := by decide +kernel
private theorem g766 : (checkRows 766 && checkCols 766) = true := by decide +kernel
private theorem g764 : (checkRows 764 && checkCols 764) = true := by decide +kernel
def chunk405 : List Nat := [768, 766, 764]
theorem pass405 : chunk405.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk405, List.all_cons, List.all_nil, g768, g766, g764, Bool.and_true]

private theorem g762 : (checkRows 762 && checkCols 762) = true := by decide +kernel
private theorem g760 : (checkRows 760 && checkCols 760) = true := by decide +kernel
private theorem g758 : (checkRows 758 && checkCols 758) = true := by decide +kernel
def chunk408 : List Nat := [762, 760, 758]
theorem pass408 : chunk408.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk408, List.all_cons, List.all_nil, g762, g760, g758, Bool.and_true]

private theorem g756 : (checkRows 756 && checkCols 756) = true := by decide +kernel
private theorem g752 : (checkRows 752 && checkCols 752) = true := by decide +kernel
private theorem g750 : (checkRows 750 && checkCols 750) = true := by decide +kernel
def chunk411 : List Nat := [756, 752, 750]
theorem pass411 : chunk411.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk411, List.all_cons, List.all_nil, g756, g752, g750, Bool.and_true]

private theorem g748 : (checkRows 748 && checkCols 748) = true := by decide +kernel
private theorem g744 : (checkRows 744 && checkCols 744) = true := by decide +kernel
private theorem g742 : (checkRows 742 && checkCols 742) = true := by decide +kernel
def chunk414 : List Nat := [748, 744, 742]
theorem pass414 : chunk414.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk414, List.all_cons, List.all_nil, g748, g744, g742, Bool.and_true]

private theorem g738 : (checkRows 738 && checkCols 738) = true := by decide +kernel
private theorem g736 : (checkRows 736 && checkCols 736) = true := by decide +kernel
private theorem g734 : (checkRows 734 && checkCols 734) = true := by decide +kernel
def chunk417 : List Nat := [738, 736, 734]
theorem pass417 : chunk417.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk417, List.all_cons, List.all_nil, g738, g736, g734, Bool.and_true]

private theorem g730 : (checkRows 730 && checkCols 730) = true := by decide +kernel
private theorem g728 : (checkRows 728 && checkCols 728) = true := by decide +kernel
private theorem g712 : (checkRows 712 && checkCols 712) = true := by decide +kernel
def chunk420 : List Nat := [730, 728, 712]
theorem pass420 : chunk420.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk420, List.all_cons, List.all_nil, g730, g728, g712, Bool.and_true]

private theorem g710 : (checkRows 710 && checkCols 710) = true := by decide +kernel
private theorem g708 : (checkRows 708 && checkCols 708) = true := by decide +kernel
private theorem g706 : (checkRows 706 && checkCols 706) = true := by decide +kernel
def chunk423 : List Nat := [710, 708, 706]
theorem pass423 : chunk423.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk423, List.all_cons, List.all_nil, g710, g708, g706, Bool.and_true]

private theorem g704 : (checkRows 704 && checkCols 704) = true := by decide +kernel
private theorem g702 : (checkRows 702 && checkCols 702) = true := by decide +kernel
private theorem g700 : (checkRows 700 && checkCols 700) = true := by decide +kernel
def chunk426 : List Nat := [704, 702, 700]
theorem pass426 : chunk426.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk426, List.all_cons, List.all_nil, g704, g702, g700, Bool.and_true]

private theorem g696 : (checkRows 696 && checkCols 696) = true := by decide +kernel
private theorem g694 : (checkRows 694 && checkCols 694) = true := by decide +kernel
private theorem g692 : (checkRows 692 && checkCols 692) = true := by decide +kernel
def chunk429 : List Nat := [696, 694, 692]
theorem pass429 : chunk429.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk429, List.all_cons, List.all_nil, g696, g694, g692, Bool.and_true]

end OddCoverEdge23
