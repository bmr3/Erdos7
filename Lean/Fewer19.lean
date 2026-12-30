import Restricted19

/-! Pick the first vertex row in each branch with the same four cell
masses. The count uses the very same row list as the local comparison. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option Elab.async false
attribute [local irreducible] reps18 maps18 groups17

def twins19 (g : ℕ) (x y : Row) : Bool :=
  (branch x == branch y) && (List.finRange 4).all fun c => mass g x c == mass g y c

theorem twins_iff19 (g : ℕ) (x y : Row) :
    twins19 g x y = true ↔ branch x = branch y ∧ ∀ c, mass g x c = mass g y c := by
  simp only [twins19,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,true_implies]

def leaders19 (g : ℕ) : List Row :=
  (List.finRange 5).filter fun x =>
    !((List.finRange 5).any fun y => decide (y < x) && twins19 g x y)

theorem leader_iff19 (g : ℕ) (x : Row) :
    x ∈ leaders19 g ↔ ∀ y, twins19 g x y = true → x ≤ y := by
  simp only [leaders19,List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h y hy => le_of_not_gt fun he => h ⟨y,he,hy⟩
  · exact fun h ⟨y,he,hy⟩ => (not_le_of_gt he) (h y hy)

def twinsSet19 (g : ℕ) (x : Row) := univ.filter fun y => twins19 g x y

lemma twins_self19 (g : ℕ) (x : Row) : x ∈ twinsSet19 g x := by
  simp [twinsSet19,twins_iff19]

def leader19 (g : ℕ) (x : Row) :=
  (twinsSet19 g x).min' ⟨x,twins_self19 g x⟩

theorem leader_spec19 (g : ℕ) (x : Row) : twins19 g x (leader19 g x) = true := by
  have h : leader19 g x ∈ twinsSet19 g x := min'_mem _ _
  exact (mem_filter.mp h).2

theorem leader_mem19 (g : ℕ) (x : Row) : leader19 g x ∈ leaders19 g := by
  rw [leader_iff19]
  intro y hy
  obtain ⟨hs,hm⟩ := (twins_iff19 ..).mp (leader_spec19 g x)
  obtain ⟨hs',hm'⟩ := (twins_iff19 ..).mp hy
  exact min'_le (twinsSet19 g x) y (mem_filter.mpr ⟨mem_univ _,(twins_iff19 ..).mpr
    ⟨hs.trans hs',fun c => (hm c).trans (hm' c)⟩⟩)

theorem leader_fixed19 {g : ℕ} {x : Row} (hx : x ∈ leaders19 g) : leader19 g x = x :=
  le_antisymm (min'_le _ _ (twins_self19 g x)) ((leader_iff19 ..).mp hx _ (leader_spec19 g x))

def normalize19 (g : ℕ) (p : Places) : Places := (leader19 g p.1,p.2)

theorem leaders_nodup19 (g : ℕ) : (leaders19 g).Nodup :=
  (List.nodup_finRange 5).filter _

def leaderWeight19 (z : ℕ × ℕ) :=
  ((leaders19 z.1).map fun x => (kept z.2 x).length).sum

def orbitJobs19 (L : List (ℕ × ℕ)) :=
  (L.map fun z => ((leaders19 z.1).map fun x =>
    ∑ y : VertY, (candidates19 z.2 (x,y)).card).sum).sum

def orbitPeaks19 (L : List (ℕ × ℕ)) :=
  (L.map fun z => (leaders19 z.1).length * Fintype.card VertY).sum

lemma jobs_one19 (w : ℕ) (l : List Row) :
    (l.map fun x => ∑ y : VertY, (candidates19 w (x,y)).card).sum =
      1568 * (l.map fun x => (kept w x).length).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]
    simp only [candidate_count19,sum_const,card_univ,smul_eq_mul,
      show Fintype.card VertY = 28 by simp [VertY,Col,OddCoverShape.Block]]
    omega

theorem orbit_jobs19 (L : List (ℕ × ℕ)) :
    orbitJobs19 L = 1568 * (L.map leaderWeight19).sum := by
  unfold orbitJobs19
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,jobs_one19,Nat.mul_add]
    rfl

theorem orbit_peaks19 (L : List (ℕ × ℕ)) :
    orbitPeaks19 L = 28 * (L.map fun z => (leaders19 z.1).length).sum := by
  unfold orbitPeaks19
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,
      show Fintype.card VertY = 28 by simp [VertY,Col,OddCoverShape.Block]]
    omega

theorem leaders_maps19 :
    (maps18.map fun z => (leaders19 z.1).length).sum = 720 ∧
      (maps18.map leaderWeight19).sum = 1714 := by decide +kernel

theorem leaders_plain19 :
    (plain19.map fun z => (leaders19 z.1).length).sum = 18 ∧
      (plain19.map leaderWeight19).sum = 39 := by decide +kernel

theorem maxima19 : (∑ r : Profile15, orbitPeaks19 (plans19 r)) = 550368 := by
  unfold plans19
  rw [sum_plans19 fixed18 plain19 maps18 orbitPeaks19 profiles_card fixed18_count,
    orbit_peaks19,orbit_peaks19,leaders_plain19.1,leaders_maps19.1]

theorem comparisons19 : (∑ r : Profile15, orbitJobs19 (plans19 r)) = 73297728 := by
  unfold plans19
  rw [sum_plans19 fixed18 plain19 maps18 orbitJobs19 profiles_card fixed18_count,
    orbit_jobs19,orbit_jobs19,leaders_plain19.2,leaders_maps19.2]

end
end OddCoverRows18
#print axioms OddCoverRows18.leader_mem19
#print axioms OddCoverRows18.maxima19
#print axioms OddCoverRows18.comparisons19
