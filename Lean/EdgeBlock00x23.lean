import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunk0 : List Nat := [3233, 3231, 3229]
theorem pass0 : chunk0.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk3 : List Nat := [3227, 3225, 3223]
theorem pass3 : chunk3.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk6 : List Nat := [3221, 3217, 3215]
theorem pass6 : chunk6.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk9 : List Nat := [3213, 3209, 3207]
theorem pass9 : chunk9.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk12 : List Nat := [3203, 3201, 3199]
theorem pass12 : chunk12.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk15 : List Nat := [3195, 3193, 3176]
theorem pass15 : chunk15.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk18 : List Nat := [3175, 3173, 3171]
theorem pass18 : chunk18.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk21 : List Nat := [3168, 3166, 3164]
theorem pass21 : chunk21.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk24 : List Nat := [3161, 3159, 3157]
theorem pass24 : chunk24.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk27 : List Nat := [3152, 3150, 3147]
theorem pass27 : chunk27.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk30 : List Nat := [3145, 3143, 3138]
theorem pass30 : chunk30.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

def chunk33 : List Nat := [3136, 3121, 3119]
theorem pass33 : chunk33.all (fun g => checkRows g && checkCols g) = true := by
  decide +kernel

end OddCoverEdge23
