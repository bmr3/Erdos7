import Focus19
import PerfectCount19
import Geometry19

/-! A common receiving column for the column and block marks. In
each row it must have either full mass or a strict lead over every
other column. The vertex must leave it unpenalized in both branches.
The receiving column is independent of both layer indices. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def wins (g : ℕ) (j : Col) : Bool :=
  (List.finRange 5).all fun i =>
    mass g i j == 154 || (List.finRange 4).all fun c =>
      (c == j) || decide (mass g i c < mass g i j)

def flags (g : ℕ) : Flags := (wins g 1,wins g 2,wins g 3)

def selectY (g : ℕ) (y : VertY) := pick (frame16 (g/560)).b (flags g) y

def retain (g : ℕ) (y : VertY) : Finset VertY :=
  match selectY g y with
  | none => univ
  | some j => {focus (frame16 (g/560)).b j 0,focus (frame16 (g/560)).b j 1}

lemma flag_wins {g : ℕ} {j : Col} (h : flag (flags g) j = true) : wins g j = true := by
  fin_cases j
  · contradiction
  · exact h
  · exact h
  · exact h

theorem receive {g : ℕ} {p : Places} {j : Col} (hj : selectY g p.2 = some j)
    (flat : Bool) (i : Row) (c : Col) (k : ℕ) (hc : c ≠ j) : policy g p flat i c j k := by
  obtain ⟨_,hf,hy,hb⟩ := pick_ok hj
  have hw := List.all_eq_true.mp (flag_wins hf) i (List.mem_finRange i)
  have hx : mass g i j = 154 ∨ mass g i c < mass g i j := by
    rcases Bool.or_eq_true_iff.mp hw with ha|ha
    · exact Or.inl (beq_iff_eq.mp ha)
    · right
      simpa only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,hc,false_or] using
        List.all_eq_true.mp ha c (List.mem_finRange c)
  have hl : mass g i c ≤ 154 := by
    have hm := (mass_cases g i c).1
    simp only [choices,mem_insert,mem_singleton] at hm
    omega
  refine ⟨by omega,Or.inr (Or.inr ?_),by omega⟩
  simp only [colUnit,if_neg hy,if_neg (hb (branch i)),zero_add,Nat.zero_le]

lemma move_focus {g : ℕ} {p : Places} {j : Col} (hj : selectY g p.2 = some j)
    (s : VertY) :
    let b := (frame16 (g/560)).b
    geometry g p s (focus b j (side b s.2)) := by
  let F := frame16 (g/560)
  have h (f : Bool) (a : VertY) :
      Reaches F (policy g p f) a (focus F.b j (side F.b a.2)) :=
    focus_reach (pick_ok hj).1 (receive hj f) a
  exact ⟨h false s,fun k => ⟨(focus F.b j (side F.b k)).2,h true (s.1,k)⟩,
    fun c => ⟨j,h true (c,s.2)⟩⟩

theorem retain_covers (g : ℕ) (r : Profile15) (p : Places) :
    CoversY (frame16 (g/560)) (terms g r) p (retain g p.2) := by
  intro s hs
  unfold retain at hs ⊢
  cases he : selectY g p.2 with
  | none => simp [he] at hs
  | some j =>
    let b := (frame16 (g/560)).b
    refine ⟨focus b j (side b s.2),?_,geometry_sound r (move_focus he s)⟩
    rcases show side b s.2 = 0 ∨ side b s.2 = 1 by omega with h|h <;> simp [h,b]

def marks (g w : ℕ) (p : Places) := trimmed w p (retain g p.2)

theorem select_eq {g w : ℕ} {r : Profile15} (hw : (g,w) ∈ plans19 r) (p : Places) :
    continuation18 g r p =
      (marks g w p).sup (fun q => rawShort (frame16 (g/560)) 12 9 (terms g r) q p) :=
  trimmed_eq hw p (retain_covers g r p)

end
end OddCoverRows19
#print axioms OddCoverRows19.receive
#print axioms OddCoverRows19.select_eq
