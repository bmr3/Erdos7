import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk72 : List Nat := [2888, 2886, 2884]
theorem pass72 : chunk72.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk75 : List Nat := [2880, 2878, 2876]
theorem pass75 : chunk75.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk78 : List Nat := [2872, 2870, 2866]
theorem pass78 : chunk78.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk81 : List Nat := [2864, 2862, 2858]
theorem pass81 : chunk81.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk84 : List Nat := [2856, 2840, 2838]
theorem pass84 : chunk84.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk87 : List Nat := [2836, 2834, 2832]
theorem pass87 : chunk87.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk90 : List Nat := [2830, 2828, 2824]
theorem pass90 : chunk90.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk93 : List Nat := [2822, 2820, 2816]
theorem pass93 : chunk93.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk96 : List Nat := [2814, 2810, 2808]
theorem pass96 : chunk96.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk99 : List Nat := [2806, 2802, 2800]
theorem pass99 : chunk99.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk102 : List Nat := [2729, 2727, 2725]
theorem pass102 : chunk102.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk105 : List Nat := [2723, 2721, 2719]
theorem pass105 : chunk105.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
