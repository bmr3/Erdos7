import Transfer19

/-! Validate explicit, independent lists of column transfers in the five
rows. Intermediate lists need not correspond to a legal pair of marks.
The initial and final loads ignore the deleted block. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

abbrev BRule := Row → Col → Col → ℕ → Bool
abbrev Path19 := List (Col × Col)
abbrev Marks19 := Col → ℕ

def marks19 (b : Fin 2) (s : VertY) (r : Row) : Marks19 :=
  fun c => (if s.1 = c then 1 else 0) +
    (if (branch r,c) ≠ (b,0) ∧ s.2 = blockNumber b (branch r,c) then 1 else 0)

def pour19 (x : Marks19) (i j : Col) : Marks19 :=
  fun c => if c = i then 0 else if c = j then x j + x i else x c

def checkPath (B : BRule) (r : Row) (x y : Marks19) : Path19 → Bool
  | [] => (List.finRange 4).all fun c => x c == y c
  | (i,j)::tail =>
    decide (i ≠ j) && B r i j (x j) &&
    decide ((x j = 0 ∧ (x i = 1 ∨ x i = 2)) ∨ (x j = 1 ∧ x i = 1)) &&
    checkPath B r (pour19 x i j) y tail

def checkPaths (b : Fin 2) (B : BRule) (s t : VertY) (moves : Row → Path19) : Bool :=
  (List.finRange 5).all fun r => checkPath B r (marks19 b s r) (marks19 b t r) (moves r)

def putRow19 (z : Array2) (r : Row) (x : Marks19) : Array2 :=
  fun p => if p.1 = r then x p.2 else z p

theorem checkPath_sound {A : Rule} {B : BRule}
    (hs : ∀ r i j k, B r i j k = true → A r i j k)
    {r : Row} {x y : Marks19} {p : Path19}
    (h : checkPath B r x y p = true) (z : Array2) :
    Relation.ReflTransGen (Step A) (putRow19 z r x) (putRow19 z r y) := by
  induction p generalizing x with
  | nil =>
    have e : x = y := by
      funext c
      exact beq_iff_eq.mp (List.all_eq_true.mp h c (List.mem_finRange c))
    rw [e]
  | cons a tail ih =>
    obtain ⟨i,j⟩ := a
    rw [checkPath,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne,hb⟩,hm⟩,ht⟩ := h
    refine Relation.ReflTransGen.head ?_ (ih ht)
    refine ⟨r,i,j,x j,x i,hne,hs _ _ _ _ hb,hm,?_,?_,?_,?_,?_⟩
    · simp [putRow19]
    · simp [putRow19]
    · simp [putRow19,pour19]
    · simp [putRow19,pour19,hne.symm]
    · rintro ⟨q,c⟩ hi hj
      by_cases e : q = r
      · subst q
        simp only [ne_eq,Prod.mk.injEq,true_and] at hi hj
        simp [putRow19,pour19,hi,hj]
      · simp [putRow19,e]

theorem rowPaths {A : Rule} {x y : Array2}
    (h : ∀ (r : Row) (z : Array2), Relation.ReflTransGen (Step A)
      (putRow19 z r fun c => x (r,c)) (putRow19 z r fun c => y (r,c))) :
    Relation.ReflTransGen (Step A) x y := by
  let mix (S : Finset Row) : Array2 := fun p => if p.1 ∈ S then y p else x p
  have go (S : Finset Row) : Relation.ReflTransGen (Step A) x (mix S) := by
    induction S using Finset.induction_on with
    | empty =>
      have e : mix ∅ = x := by funext p; simp [mix]
      rw [e]
    | @insert r S hr ih =>
      have e : putRow19 (mix S) r (fun c => x (r,c)) = mix S := by
        funext p
        rcases p with ⟨q,c⟩
        by_cases eq : q = r
        · subst q
          simp [putRow19,mix,hr]
        · simp [putRow19,eq]
      have f : putRow19 (mix S) r (fun c => y (r,c)) = mix (insert r S) := by
        funext p
        rcases p with ⟨q,c⟩
        by_cases eq : q = r
        · subst q
          simp [putRow19,mix]
        · simp [putRow19,mix,eq]
      have hr' := h r (mix S)
      rw [e,f] at hr'
      exact ih.trans hr'
  have e : mix univ = y := by funext p; simp [mix]
  exact e ▸ go univ

private theorem represents_marks (F : Frame) (s : VertY) :
    Represents F s (fun z => marks19 F.b s z.1 z.2) := by
  intro z hz
  have hh := (mem_filter.mp hz).2.1
  simp only [marks19,and_iff_right hh,Frame.block]

theorem checkPaths_sound {F : Frame} {A : Rule} {B : BRule} {s t : VertY}
    {moves : Row → Path19} (hs : ∀ r i j k, B r i j k = true → A r i j k)
    (h : checkPaths F.b B s t moves = true) : Reaches F A s t := by
  refine ⟨_,_,represents_marks F s,represents_marks F t,rowPaths ?_⟩
  intro r z
  exact checkPath_sound hs (List.all_eq_true.mp h r (List.mem_finRange r)) z

end
end OddCoverRows19
#print axioms OddCoverRows19.checkPaths_sound
