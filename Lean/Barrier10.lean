import Hinge10

/-! Exact separation for six explicit lower vectors.
Area units are 1/120; lower costs have denominator 10^13.
The interpretation of the cost vectors via admissible layer choices is
checked by obstruccion.py and is outside this module. -/
namespace OddCoverBarrier
noncomputable section
abbrev Table := List (ℕ × ℕ)
def weighted (f : ℕ × ℕ → ℕ) (w : ℕ → ℝ) : Table → ℝ
  | [] => 0
  | b :: t => w t.length * (f b : ℝ) + weighted f w t

def deficit (r : ℕ) : Table → ℕ
  | [] => 0
  | (a,l) :: t => (r*a-120*l) + deficit r t

theorem bound (r : ℕ) (w : ℕ → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (T : Table) :
    (r:ℝ) * weighted Prod.fst w T - 120 * weighted Prod.snd w T ≤ (deficit r T : ℝ) := by
  induction T with
  | nil => simp [weighted, deficit]
  | cons x t ih =>
    rcases x with ⟨a,l⟩
    have h : w t.length * ((r:ℝ)*a-120*l) ≤ ((r*a-120*l : ℕ) : ℝ) := by
      rcases le_total (120*l) (r*a) with h|h
      · rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        have h' : (120:ℝ)*l ≤ (r:ℝ)*a := by exact_mod_cast h
        exact mul_le_of_le_one_left (sub_nonneg.mpr h') (hw _).2
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have h' : (r:ℝ)*a ≤ (120:ℝ)*l := by exact_mod_cast h
        exact mul_nonpos_of_nonneg_of_nonpos (hw _).1 (sub_nonpos.mpr h')
    simp only [weighted, deficit, Nat.cast_add]
    linarith

def Separated (r : ℕ) (T : Table) : Prop :=
  ∀ w : ℕ → ℝ, (∀ i, w i ∈ Set.Icc (0:ℝ) 1) →
    (r:ℝ) * (weighted Prod.fst w T - 105) < 120 * weighted Prod.snd w T

theorem separate {r : ℕ} {T : Table} (h : deficit r T < 105*r) : Separated r T := by
  intro w hw
  have e : (deficit r T : ℝ) < 105*(r:ℝ) := by exact_mod_cast h
  linarith [bound r w hw T]

def data29_1 : Table := [
  (120, 10399991623599),
  (90, 4499828426503),
  (120, 6485404478980),
  (60, 4508876768302),
  (60, 5089344376459),
  (45, 2852633895071),
  (60, 5195312425148),
  (120, 10399977774586),
  (60, 5199986023313),
  (120, 10399961530441),
  (120, 10399976880241),
  (60, 5199985473972),
  (120, 10399962101301),
  (120, 10399976208846),
  (60, 5199984762727),
  (120, 10399958972345)]
theorem obstruction29_1 : Separated 10400000000000 data29_1 := by
  apply separate
  decide +kernel
#print axioms obstruction29_1

def data29_0 : Table := [
  (120, 10409991874655),
  (90, 4615868655341),
  (120, 6928382551659),
  (60, 4380617827782),
  (60, 5060531533517),
  (45, 2824899070190),
  (60, 5012869466887),
  (120, 10409977352280),
  (60, 5185721846416),
  (120, 10409965220371),
  (120, 10409975899337),
  (60, 5106828699947),
  (120, 10409960527098),
  (120, 10409977037489),
  (60, 5204986358975),
  (120, 10409963475827)]
theorem obstruction29_0 : Separated 10410000000000 data29_0 := by
  apply separate
  decide +kernel
#print axioms obstruction29_0

def data31_1 : Table := [
  (120, 10289989747336),
  (90, 4367921097886),
  (120, 6686721075572),
  (60, 4322321454485),
  (60, 5144993734314),
  (45, 2762524260274),
  (60, 5144986853423),
  (120, 10289975717754),
  (60, 5144985053595),
  (120, 10289959440797),
  (120, 10289976538403),
  (60, 5078704914234),
  (120, 10289961905186),
  (120, 10289977477240),
  (60, 5144985937004),
  (120, 10289965773009)]
theorem obstruction31_1 : Separated 10290000000000 data31_1 := by
  apply separate
  decide +kernel
#print axioms obstruction31_1

def data31_0 : Table := [
  (120, 8853244765941),
  (90, 4973157324848),
  (120, 8301155003876),
  (60, 4409740103601),
  (60, 4615060576678),
  (45, 2767979952374),
  (60, 5001900189653),
  (120, 10299975523018),
  (60, 5121200280251),
  (120, 10299957114872),
  (120, 10299978288743),
  (60, 5085358867855),
  (120, 10299967951134),
  (120, 10299977217824),
  (60, 5055878254821),
  (120, 10299963434364)]
theorem obstruction31_0 : Separated 10300000000000 data31_0 := by
  apply separate
  decide +kernel
#print axioms obstruction31_0

def data37_1 : Table := [
  (120, 10079986527686),
  (90, 4547650429749),
  (120, 6499771330559),
  (60, 4252076506445),
  (60, 4845393369140),
  (45, 2723652435290),
  (60, 5007922947112),
  (120, 10079969087479),
  (60, 5039982420267),
  (120, 10079964133611),
  (120, 10079964769594),
  (60, 4966105046484),
  (120, 10079952862469),
  (120, 10079965694485),
  (60, 5039981442845),
  (120, 10079956751441)]
theorem obstruction37_1 : Separated 10080000000000 data37_1 := by
  apply separate
  decide +kernel
#print axioms obstruction37_1

def data37_0 : Table := [
  (120, 10079982368896),
  (90, 4604345525216),
  (120, 6513264495705),
  (60, 4237277130832),
  (60, 5039990844229),
  (45, 2744625133949),
  (60, 5034869934245),
  (120, 10079969095022),
  (60, 4868734133584),
  (120, 10079961790907),
  (120, 10079967024817),
  (60, 5023849717507),
  (120, 10079957699490),
  (120, 10079966415255),
  (60, 5007147526492),
  (120, 10079957780683)]
theorem obstruction37_0 : Separated 10080000000000 data37_0 := by
  apply separate
  decide +kernel
#print axioms obstruction37_0

end
end OddCoverBarrier
