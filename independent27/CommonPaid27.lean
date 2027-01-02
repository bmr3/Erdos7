import MarkDue27
import Mark27x0
import Mark27x1
import Mark27x2
import Mark27x3

namespace FastMark27
open CommonCorner26 OddCoverShape OddCoverReplay24
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000
set_option Elab.async false
attribute [local irreducible] newJobs

lemma combine {xs : List (Entry × Quad)} {n : ℕ}
    (a : ((xs.drop n).take 3820).all verify = true)
    (b : (xs.drop (n+3820)).all verify = true) : (xs.drop n).all verify = true := by
  rw [← List.take_append_drop 3820 (xs.drop n),List.all_append,List.drop_drop,a,b]
  rfl

theorem all_paid : Fewer := by
  have a := combine (xs:=newJobs) (n:=7640) verified2 verified3
  have b := combine (xs:=newJobs) (n:=3820) verified1 a
  have c := combine (xs:=newJobs) (n:=0) verified0 b
  rw [List.drop_zero] at c
  exact fun w hw => due (List.all_eq_true.mp c w hw)
end FastMark27
#print axioms FastMark27.all_paid
