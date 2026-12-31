import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk180 : List Nat := [2368, 2366, 2362]
theorem pass180 : chunk180.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk183 : List Nat := [2360, 2356, 2354]
theorem pass183 : chunk183.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk186 : List Nat := [2352, 2281, 2279]
theorem pass186 : chunk186.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk189 : List Nat := [2277, 2275, 2273]
theorem pass189 : chunk189.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk192 : List Nat := [2271, 2269, 2265]
theorem pass192 : chunk192.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk195 : List Nat := [2263, 2259, 2257]
theorem pass195 : chunk195.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk198 : List Nat := [2255, 2251, 2249]
theorem pass198 : chunk198.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk201 : List Nat := [2245, 2243, 2241]
theorem pass201 : chunk201.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk204 : List Nat := [2113, 2111, 2109]
theorem pass204 : chunk204.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk207 : List Nat := [2107, 2105, 2103]
theorem pass207 : chunk207.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk210 : List Nat := [2101, 2097, 2095]
theorem pass210 : chunk210.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk213 : List Nat := [2091, 2089, 2087]
theorem pass213 : chunk213.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
