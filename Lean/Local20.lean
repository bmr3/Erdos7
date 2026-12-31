import Toll20
import Restricted19

/-! All nonzero permissions used by a group have to respect its
actual masses and its residual site. This is independent of the profile. -/
namespace OddCoverBits20
open OddCoverLive OddCoverShape OddCoverGroups OddCoverRows18
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option Elab.async false

def valid (g : ℕ) :=
  let b := (frame16 (g/560)).b
  (slice g (book b).root == all28) &&
    (List.finRange 5).all fun i => (List.finRange 4).all fun c =>
      (List.finRange 4).all fun j =>
        localCheck g b (branch i) c j (mass g i c) (mass g i j)

theorem mapped_valid : (maps18.all fun z => valid z.1) = true := by decide +kernel
theorem plain_valid : (plain19.all fun z => valid z.1) = true := by decide +kernel

end
end OddCoverBits20
#print axioms OddCoverBits20.mapped_valid
#print axioms OddCoverBits20.plain_valid
