import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk252 : List Nat := [1964, 1962, 1960]
theorem pass252 : chunk252.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk255 : List Nat := [1833, 1831, 1829]
theorem pass255 : chunk255.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk258 : List Nat := [1827, 1825, 1822]
theorem pass258 : chunk258.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk261 : List Nat := [1821, 1816, 1815]
theorem pass261 : chunk261.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk264 : List Nat := [1810, 1808, 1806]
theorem pass264 : chunk264.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk267 : List Nat := [1802, 1800, 1796]
theorem pass267 : chunk267.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk270 : List Nat := [1794, 1792, 1777]
theorem pass270 : chunk270.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk273 : List Nat := [1775, 1773, 1771]
theorem pass273 : chunk273.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk276 : List Nat := [1769, 1767, 1765]
theorem pass276 : chunk276.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk279 : List Nat := [1760, 1759, 1755]
theorem pass279 : chunk279.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk282 : List Nat := [1753, 1751, 1746]
theorem pass282 : chunk282.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk285 : List Nat := [1744, 1741, 1739]
theorem pass285 : chunk285.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
