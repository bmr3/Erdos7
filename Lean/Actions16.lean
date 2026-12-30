import Orbit15

/-! The primary key and each observed code transform under the same
permutation of rows, columns and blocks. Branches remain fixed. -/
namespace OddCoverShape
noncomputable section
variable {F : Frame}

def Reorder.v16 (T : Reorder F) : Equiv.Perm (Row × VertY) :=
  T.rows.prodCongr (T.cols.prodCongr T.blocks)

def Reorder.q16 (T : Reorder F) : Equiv.Perm Quad :=
  (Equiv.refl _).prodCongr T.v16

end
end OddCoverShape
