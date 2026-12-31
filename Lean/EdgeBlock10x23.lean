import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem g1036 : (checkRows 1036 && checkCols 1036) = true := by decide +kernel
private theorem g1033 : (checkRows 1033 && checkCols 1033) = true := by decide +kernel
private theorem g1031 : (checkRows 1031 && checkCols 1031) = true := by decide +kernel
def chunk360 : List Nat := [1036, 1033, 1031]
theorem pass360 : chunk360.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk360, List.all_cons, List.all_nil, g1036, g1033, g1031, Bool.and_true]

private theorem g1029 : (checkRows 1029 && checkCols 1029) = true := by decide +kernel
private theorem g1024 : (checkRows 1024 && checkCols 1024) = true := by decide +kernel
private theorem g1023 : (checkRows 1023 && checkCols 1023) = true := by decide +kernel
def chunk363 : List Nat := [1029, 1024, 1023]
theorem pass363 : chunk363.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk363, List.all_cons, List.all_nil, g1029, g1024, g1023, Bool.and_true]

private theorem g1019 : (checkRows 1019 && checkCols 1019) = true := by decide +kernel
private theorem g1017 : (checkRows 1017 && checkCols 1017) = true := by decide +kernel
private theorem g1015 : (checkRows 1015 && checkCols 1015) = true := by decide +kernel
def chunk366 : List Nat := [1019, 1017, 1015]
theorem pass366 : chunk366.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk366, List.all_cons, List.all_nil, g1019, g1017, g1015, Bool.and_true]

private theorem g1010 : (checkRows 1010 && checkCols 1010) = true := by decide +kernel
private theorem g1008 : (checkRows 1008 && checkCols 1008) = true := by decide +kernel
private theorem g993 : (checkRows 993 && checkCols 993) = true := by decide +kernel
def chunk369 : List Nat := [1010, 1008, 993]
theorem pass369 : chunk369.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk369, List.all_cons, List.all_nil, g1010, g1008, g993, Bool.and_true]

private theorem g991 : (checkRows 991 && checkCols 991) = true := by decide +kernel
private theorem g989 : (checkRows 989 && checkCols 989) = true := by decide +kernel
private theorem g987 : (checkRows 987 && checkCols 987) = true := by decide +kernel
def chunk372 : List Nat := [991, 989, 987]
theorem pass372 : chunk372.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk372, List.all_cons, List.all_nil, g991, g989, g987, Bool.and_true]

private theorem g984 : (checkRows 984 && checkCols 984) = true := by decide +kernel
private theorem g983 : (checkRows 983 && checkCols 983) = true := by decide +kernel
private theorem g980 : (checkRows 980 && checkCols 980) = true := by decide +kernel
def chunk375 : List Nat := [984, 983, 980]
theorem pass375 : chunk375.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk375, List.all_cons, List.all_nil, g984, g983, g980, Bool.and_true]

private theorem g977 : (checkRows 977 && checkCols 977) = true := by decide +kernel
private theorem g974 : (checkRows 974 && checkCols 974) = true := by decide +kernel
private theorem g973 : (checkRows 973 && checkCols 973) = true := by decide +kernel
def chunk378 : List Nat := [977, 974, 973]
theorem pass378 : chunk378.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk378, List.all_cons, List.all_nil, g977, g974, g973, Bool.and_true]

private theorem g968 : (checkRows 968 && checkCols 968) = true := by decide +kernel
private theorem g966 : (checkRows 966 && checkCols 966) = true := by decide +kernel
private theorem g963 : (checkRows 963 && checkCols 963) = true := by decide +kernel
def chunk381 : List Nat := [968, 966, 963]
theorem pass381 : chunk381.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk381, List.all_cons, List.all_nil, g968, g966, g963, Bool.and_true]

private theorem g961 : (checkRows 961 && checkCols 961) = true := by decide +kernel
private theorem g959 : (checkRows 959 && checkCols 959) = true := by decide +kernel
private theorem g954 : (checkRows 954 && checkCols 954) = true := by decide +kernel
def chunk384 : List Nat := [961, 959, 954]
theorem pass384 : chunk384.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk384, List.all_cons, List.all_nil, g961, g959, g954, Bool.and_true]

private theorem g952 : (checkRows 952 && checkCols 952) = true := by decide +kernel
private theorem g880 : (checkRows 880 && checkCols 880) = true := by decide +kernel
private theorem g879 : (checkRows 879 && checkCols 879) = true := by decide +kernel
def chunk387 : List Nat := [952, 880, 879]
theorem pass387 : chunk387.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk387, List.all_cons, List.all_nil, g952, g880, g879, Bool.and_true]

private theorem g876 : (checkRows 876 && checkCols 876) = true := by decide +kernel
private theorem g875 : (checkRows 875 && checkCols 875) = true := by decide +kernel
private theorem g872 : (checkRows 872 && checkCols 872) = true := by decide +kernel
def chunk390 : List Nat := [876, 875, 872]
theorem pass390 : chunk390.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk390, List.all_cons, List.all_nil, g876, g875, g872, Bool.and_true]

private theorem g870 : (checkRows 870 && checkCols 870) = true := by decide +kernel
private theorem g868 : (checkRows 868 && checkCols 868) = true := by decide +kernel
private theorem g864 : (checkRows 864 && checkCols 864) = true := by decide +kernel
def chunk393 : List Nat := [870, 868, 864]
theorem pass393 : chunk393.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk393, List.all_cons, List.all_nil, g870, g868, g864, Bool.and_true]

end OddCoverEdge23
