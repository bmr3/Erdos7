import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk144 : List Nat := [2543, 2539, 2537]
theorem pass144 : chunk144.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk147 : List Nat := [2535, 2531, 2528]
theorem pass147 : chunk147.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk150 : List Nat := [2524, 2522, 2520]
theorem pass150 : chunk150.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk153 : List Nat := [2448, 2447, 2445]
theorem pass153 : chunk153.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk156 : List Nat := [2443, 2441, 2439]
theorem pass156 : chunk156.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk159 : List Nat := [2437, 2433, 2431]
theorem pass159 : chunk159.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk162 : List Nat := [2427, 2425, 2423]
theorem pass162 : chunk162.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk165 : List Nat := [2418, 2416, 2412]
theorem pass165 : chunk165.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk168 : List Nat := [2410, 2408, 2392]
theorem pass168 : chunk168.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk171 : List Nat := [2391, 2388, 2387]
theorem pass171 : chunk171.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk174 : List Nat := [2385, 2383, 2381]
theorem pass174 : chunk174.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk177 : List Nat := [2376, 2374, 2370]
theorem pass177 : chunk177.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
