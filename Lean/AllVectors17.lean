import VectorA17
import VectorB17
import VectorC17
import VectorD17
import VectorE17
import VectorF17
import VectorG17
import VectorH17
import VectorI17
import VectorJ17
import VectorK17
import VectorL17

namespace OddCoverVectors
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

def vectorMiddle : List Entry := vectora17
theorem vectorMiddle_ok : vectorMiddle.all verify = true := by
  simp only [vectorMiddle,List.all_append,vectora17_ok,Bool.and_self]

def vectorMain : List Entry := vectorb17 ++ vectorc17 ++ vectord17 ++ vectore17 ++ vectorf17 ++ vectorg17
theorem vectorMain_ok : vectorMain.all verify = true := by
  simp only [vectorMain,List.all_append,vectorb17_ok,vectorc17_ok,vectord17_ok,vectore17_ok,vectorf17_ok,vectorg17_ok,Bool.and_self]

def vectorLeaf : List Entry := vectorh17 ++ vectori17 ++ vectorj17 ++ vectork17 ++ vectorl17
theorem vectorLeaf_ok : vectorLeaf.all verify = true := by
  simp only [vectorLeaf,List.all_append,vectorh17_ok,vectori17_ok,vectorj17_ok,vectork17_ok,vectorl17_ok,Bool.and_self]

end OddCoverVectors
