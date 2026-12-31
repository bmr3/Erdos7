import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk36 : List Nat := [3117, 3115, 3112]
theorem pass36 : chunk36.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk39 : List Nat := [3110, 3108, 3104]
theorem pass39 : chunk39.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk42 : List Nat := [3102, 3100, 3096]
theorem pass42 : chunk42.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk45 : List Nat := [3094, 3090, 3088]
theorem pass45 : chunk45.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk48 : List Nat := [3086, 3082, 3080]
theorem pass48 : chunk48.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk51 : List Nat := [2952, 2950, 2948]
theorem pass51 : chunk51.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk54 : List Nat := [2946, 2944, 2942]
theorem pass54 : chunk54.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk57 : List Nat := [2940, 2936, 2934]
theorem pass57 : chunk57.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk60 : List Nat := [2932, 2928, 2926]
theorem pass60 : chunk60.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk63 : List Nat := [2922, 2920, 2918]
theorem pass63 : chunk63.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk66 : List Nat := [2914, 2912, 2896]
theorem pass66 : chunk66.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk69 : List Nat := [2894, 2892, 2890]
theorem pass69 : chunk69.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
