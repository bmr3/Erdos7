import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk108 : List Nat := [2717, 2713, 2711]
theorem pass108 : chunk108.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk111 : List Nat := [2707, 2705, 2703]
theorem pass111 : chunk111.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk114 : List Nat := [2699, 2697, 2692]
theorem pass114 : chunk114.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk117 : List Nat := [2690, 2688, 2673]
theorem pass117 : chunk117.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk120 : List Nat := [2671, 2669, 2667]
theorem pass120 : chunk120.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk123 : List Nat := [2665, 2663, 2661]
theorem pass123 : chunk123.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk126 : List Nat := [2657, 2655, 2650]
theorem pass126 : chunk126.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk129 : List Nat := [2649, 2646, 2643]
theorem pass129 : chunk129.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk132 : List Nat := [2640, 2636, 2634]
theorem pass132 : chunk132.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk135 : List Nat := [2632, 2561, 2559]
theorem pass135 : chunk135.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk138 : List Nat := [2557, 2555, 2553]
theorem pass138 : chunk138.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk141 : List Nat := [2551, 2549, 2545]
theorem pass141 : chunk141.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
