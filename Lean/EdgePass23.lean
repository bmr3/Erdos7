import EdgeBlock00x23
import EdgeBlock01x23
import EdgeBlock02x23
import EdgeBlock03x23
import EdgeBlock04x23
import EdgeBlock05x23
import EdgeBlock06x23
import EdgeBlock07x23
import EdgeBlock08x23
import EdgeBlock09x23
import EdgeBlock10x23
import EdgeBlock11x23
import EdgeBlock12x23
import EdgeBlock13x23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

def chunks : List (List Nat) := [
  chunk0, chunk3, chunk6, chunk9, chunk12, chunk15,
  chunk18, chunk21, chunk24, chunk27, chunk30, chunk33,
  chunk36, chunk39, chunk42, chunk45, chunk48, chunk51,
  chunk54, chunk57, chunk60, chunk63, chunk66, chunk69,
  chunk72, chunk75, chunk78, chunk81, chunk84, chunk87,
  chunk90, chunk93, chunk96, chunk99, chunk102, chunk105,
  chunk108, chunk111, chunk114, chunk117, chunk120, chunk123,
  chunk126, chunk129, chunk132, chunk135, chunk138, chunk141,
  chunk144, chunk147, chunk150, chunk153, chunk156, chunk159,
  chunk162, chunk165, chunk168, chunk171, chunk174, chunk177,
  chunk180, chunk183, chunk186, chunk189, chunk192, chunk195,
  chunk198, chunk201, chunk204, chunk207, chunk210, chunk213,
  chunk216, chunk219, chunk222, chunk225, chunk228, chunk231,
  chunk234, chunk237, chunk240, chunk243, chunk246, chunk249,
  chunk252, chunk255, chunk258, chunk261, chunk264, chunk267,
  chunk270, chunk273, chunk276, chunk279, chunk282, chunk285,
  chunk288, chunk291, chunk294, chunk297, chunk300, chunk303,
  chunk306, chunk309, chunk312, chunk315, chunk318, chunk321,
  chunk324, chunk327, chunk330, chunk333, chunk336, chunk339,
  chunk342, chunk345, chunk348, chunk351, chunk354, chunk357,
  chunk360, chunk363, chunk366, chunk369, chunk372, chunk375,
  chunk378, chunk381, chunk384, chunk387, chunk390, chunk393,
  chunk396, chunk399, chunk402, chunk405, chunk408, chunk411,
  chunk414, chunk417, chunk420, chunk423, chunk426, chunk429,
  chunk432, chunk435, chunk438, chunk441, chunk444, chunk447,
  chunk450, chunk453, chunk456, chunk459, chunk462, chunk465,
  chunk468, chunk471, chunk474, chunk477, chunk480, chunk483,
  chunk486, chunk489, chunk492, chunk495, chunk498, chunk501]

theorem roster : chunks.flatten = groups17 ∧ groups17.length = 504 := by decide +kernel

theorem all_edges : groups17.all (fun g => checkRows g && checkCols g) = true := by
  rw [← roster.1, List.all_flatten]
  simp only [chunks, List.all_cons, List.all_nil,
    pass0, pass3, pass6, pass9, pass12, pass15,
    pass18, pass21, pass24, pass27, pass30, pass33,
    pass36, pass39, pass42, pass45, pass48, pass51,
    pass54, pass57, pass60, pass63, pass66, pass69,
    pass72, pass75, pass78, pass81, pass84, pass87,
    pass90, pass93, pass96, pass99, pass102, pass105,
    pass108, pass111, pass114, pass117, pass120, pass123,
    pass126, pass129, pass132, pass135, pass138, pass141,
    pass144, pass147, pass150, pass153, pass156, pass159,
    pass162, pass165, pass168, pass171, pass174, pass177,
    pass180, pass183, pass186, pass189, pass192, pass195,
    pass198, pass201, pass204, pass207, pass210, pass213,
    pass216, pass219, pass222, pass225, pass228, pass231,
    pass234, pass237, pass240, pass243, pass246, pass249,
    pass252, pass255, pass258, pass261, pass264, pass267,
    pass270, pass273, pass276, pass279, pass282, pass285,
    pass288, pass291, pass294, pass297, pass300, pass303,
    pass306, pass309, pass312, pass315, pass318, pass321,
    pass324, pass327, pass330, pass333, pass336, pass339,
    pass342, pass345, pass348, pass351, pass354, pass357,
    pass360, pass363, pass366, pass369, pass372, pass375,
    pass378, pass381, pass384, pass387, pass390, pass393,
    pass396, pass399, pass402, pass405, pass408, pass411,
    pass414, pass417, pass420, pass423, pass426, pass429,
    pass432, pass435, pass438, pass441, pass444, pass447,
    pass450, pass453, pass456, pass459, pass462, pass465,
    pass468, pass471, pass474, pass477, pass480, pass483,
    pass486, pass489, pass492, pass495, pass498, pass501, Bool.and_true]

theorem all_rows (g : Nat) (hg : g ∈ groups17) (i : R) : rows g i = rowLimit g i := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_edges g hg)).1
  exact eq_of_beq (List.all_eq_true.mp h i (List.mem_finRange i))

theorem all_cols (g : Nat) (hg : g ∈ groups17) (j : Y) : cols g j = colLimit g j := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_edges g hg)).2
  have k := List.all_eq_true.mp h j.1 (List.mem_finRange _)
  exact eq_of_beq (List.all_eq_true.mp k j.2 (List.mem_finRange _))

end OddCoverEdge23
#print axioms OddCoverEdge23.all_rows
#print axioms OddCoverEdge23.all_cols
