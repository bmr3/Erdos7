import EdgeCore23

namespace OddCoverEdge23
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem g1737 : (checkRows 1737 && checkCols 1737) = true := by decide +kernel
private theorem g1721 : (checkRows 1721 && checkCols 1721) = true := by decide +kernel
private theorem g1719 : (checkRows 1719 && checkCols 1719) = true := by decide +kernel
def chunk288 : List Nat := [1737, 1721, 1719]
theorem pass288 : chunk288.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk288, List.all_cons, List.all_nil, g1737, g1721, g1719, Bool.and_true]

private theorem g1717 : (checkRows 1717 && checkCols 1717) = true := by decide +kernel
private theorem g1715 : (checkRows 1715 && checkCols 1715) = true := by decide +kernel
private theorem g1713 : (checkRows 1713 && checkCols 1713) = true := by decide +kernel
def chunk291 : List Nat := [1717, 1715, 1713]
theorem pass291 : chunk291.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk291, List.all_cons, List.all_nil, g1717, g1715, g1713, Bool.and_true]

private theorem g1711 : (checkRows 1711 && checkCols 1711) = true := by decide +kernel
private theorem g1709 : (checkRows 1709 && checkCols 1709) = true := by decide +kernel
private theorem g1705 : (checkRows 1705 && checkCols 1705) = true := by decide +kernel
def chunk294 : List Nat := [1711, 1709, 1705]
theorem pass294 : chunk294.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk294, List.all_cons, List.all_nil, g1711, g1709, g1705, Bool.and_true]

private theorem g1703 : (checkRows 1703 && checkCols 1703) = true := by decide +kernel
private theorem g1699 : (checkRows 1699 && checkCols 1699) = true := by decide +kernel
private theorem g1697 : (checkRows 1697 && checkCols 1697) = true := by decide +kernel
def chunk297 : List Nat := [1703, 1699, 1697]
theorem pass297 : chunk297.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk297, List.all_cons, List.all_nil, g1703, g1699, g1697, Bool.and_true]

private theorem g1695 : (checkRows 1695 && checkCols 1695) = true := by decide +kernel
private theorem g1691 : (checkRows 1691 && checkCols 1691) = true := by decide +kernel
private theorem g1689 : (checkRows 1689 && checkCols 1689) = true := by decide +kernel
def chunk300 : List Nat := [1695, 1691, 1689]
theorem pass300 : chunk300.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk300, List.all_cons, List.all_nil, g1695, g1691, g1689, Bool.and_true]

private theorem g1685 : (checkRows 1685 && checkCols 1685) = true := by decide +kernel
private theorem g1683 : (checkRows 1683 && checkCols 1683) = true := by decide +kernel
private theorem g1681 : (checkRows 1681 && checkCols 1681) = true := by decide +kernel
def chunk303 : List Nat := [1685, 1683, 1681]
theorem pass303 : chunk303.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk303, List.all_cons, List.all_nil, g1685, g1683, g1681, Bool.and_true]

private theorem g1537 : (checkRows 1537 && checkCols 1537) = true := by decide +kernel
private theorem g1535 : (checkRows 1535 && checkCols 1535) = true := by decide +kernel
private theorem g1531 : (checkRows 1531 && checkCols 1531) = true := by decide +kernel
def chunk306 : List Nat := [1537, 1535, 1531]
theorem pass306 : chunk306.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk306, List.all_cons, List.all_nil, g1537, g1535, g1531, Bool.and_true]

private theorem g1529 : (checkRows 1529 && checkCols 1529) = true := by decide +kernel
private theorem g1527 : (checkRows 1527 && checkCols 1527) = true := by decide +kernel
private theorem g1521 : (checkRows 1521 && checkCols 1521) = true := by decide +kernel
def chunk309 : List Nat := [1529, 1527, 1521]
theorem pass309 : chunk309.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk309, List.all_cons, List.all_nil, g1529, g1527, g1521, Bool.and_true]

private theorem g1514 : (checkRows 1514 && checkCols 1514) = true := by decide +kernel
private theorem g1512 : (checkRows 1512 && checkCols 1512) = true := by decide +kernel
private theorem g1481 : (checkRows 1481 && checkCols 1481) = true := by decide +kernel
def chunk312 : List Nat := [1514, 1512, 1481]
theorem pass312 : chunk312.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk312, List.all_cons, List.all_nil, g1514, g1512, g1481, Bool.and_true]

private theorem g1479 : (checkRows 1479 && checkCols 1479) = true := by decide +kernel
private theorem g1475 : (checkRows 1475 && checkCols 1475) = true := by decide +kernel
private theorem g1473 : (checkRows 1473 && checkCols 1473) = true := by decide +kernel
def chunk315 : List Nat := [1479, 1475, 1473]
theorem pass315 : chunk315.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk315, List.all_cons, List.all_nil, g1479, g1475, g1473, Bool.and_true]

private theorem g1471 : (checkRows 1471 && checkCols 1471) = true := by decide +kernel
private theorem g1464 : (checkRows 1464 && checkCols 1464) = true := by decide +kernel
private theorem g1458 : (checkRows 1458 && checkCols 1458) = true := by decide +kernel
def chunk318 : List Nat := [1471, 1464, 1458]
theorem pass318 : chunk318.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk318, List.all_cons, List.all_nil, g1471, g1464, g1458, Bool.and_true]

private theorem g1456 : (checkRows 1456 && checkCols 1456) = true := by decide +kernel
private theorem g1425 : (checkRows 1425 && checkCols 1425) = true := by decide +kernel
private theorem g1423 : (checkRows 1423 && checkCols 1423) = true := by decide +kernel
def chunk321 : List Nat := [1456, 1425, 1423]
theorem pass321 : chunk321.all (fun g => checkRows g && checkCols g) = true := by
  simp only [chunk321, List.all_cons, List.all_nil, g1456, g1425, g1423, Bool.and_true]

end OddCoverEdge23
