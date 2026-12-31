import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk216 : List Nat := [2083, 2081, 2076]
theorem pass216 : chunk216.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk219 : List Nat := [2074, 2072, 2057]
theorem pass219 : chunk219.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk222 : List Nat := [2055, 2053, 2051]
theorem pass222 : chunk222.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk225 : List Nat := [2049, 2047, 2045]
theorem pass225 : chunk225.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk228 : List Nat := [2041, 2039, 2035]
theorem pass228 : chunk228.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk231 : List Nat := [2033, 2031, 2026]
theorem pass231 : chunk231.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk234 : List Nat := [2024, 2020, 2018]
theorem pass234 : chunk234.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk237 : List Nat := [2016, 2001, 1999]
theorem pass237 : chunk237.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk240 : List Nat := [1997, 1995, 1993]
theorem pass240 : chunk240.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk243 : List Nat := [1991, 1989, 1985]
theorem pass243 : chunk243.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk246 : List Nat := [1983, 1979, 1976]
theorem pass246 : chunk246.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk249 : List Nat := [1975, 1971, 1969]
theorem pass249 : chunk249.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
