import ShadowProof26
import Jobs26

namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns OddCoverSum21.select
abbrev Caps := ℕ → Fin 2 → ℕ

def Paid (C : Caps) : Prop := ∀ g, g = 1719 ∨ g = 1775 →
    ∀ b : Fin 2, ∀ i : Fin 39, ∀ u < 12, 0 < u →
    freeAt g (rate g (lane i) (decodeV16 27)) b u 0 ≤
      up (OddCoverBatch21.slot (C g b) (39*u+i.val)) (denX u * denY 0)

def columnAmount (C : Caps) (e : Entry) (b : Fin 2) :=
  ((List.range 11).map (fun u => up (OddCoverBatch21.slot (C e.g b)
    (39*(u+1)+plane e.tag)) (denX (u+1)*denY 0))).sum

def extraAmount (C : Caps) (e a : Entry) (x : ℕ) (b : Fin 2) :=
  piece a.amounts x 12 + columnAmount C e b

theorem extraSource {I : TableOfEntries} {C : Caps} (hp : Paid C) (hs : Splits I)
    {e a : Entry} {x k : ℕ} {b : Fin 2} (ha : pick I k = some a)
    (hx : x < 140) (h₁ : (decodeV16 x).1 = (decodeV16 e.key).1)
    (h₂ : (decodeV16 27).2 = (decodeV16 e.key).2)
    (hc : e.g = 1719 ∨ e.g = 1775) (ht' : plane e.tag < 39)
    (h₃ : agrees e a x x b.val = true) (q : Quad) (hb : q.1 = b) :
    secondPart e q ≤ extraAmount C e a x b := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h₃
  obtain ⟨⟨⟨⟨ht,hg⟩,hk⟩,hz⟩,_⟩ := h₃
  obtain ⟨xs,hxs,hm⟩ := pick_mem I ha
  let f := commonAt e.g (primary e.tag e.g e.key) q
  have hX : rowSum f + insideSum f ≤ piece a.amounts x 12 := by
    have h := getX (hs xs hxs a hm x hx hz b hk)
    rw [ht,hg,← hb] at h
    exact (byX _ _ _ _ h₁ q).trans h
  have hY : columnSum (fun u => f u 0) ≤ columnAmount C e b := by
    unfold columnAmount
    rw [← List.sum_toFinset _ (List.nodup_range)]
    rw [show (List.range 11).toFinset = range 11 by ext; simp]
    refine Finset.sum_le_sum fun u hu => ?_
    apply le_trans (byY e.g e.tag _ _ h₂ q u)
    let i : Fin 39 := ⟨plane e.tag,ht'⟩
    rw [at_plane (i:=i) (t:=e.tag) rfl,hb]
    exact hp e.g hc b i _ (Nat.succ_lt_succ (mem_range.mp hu)) (by omega)
  change rowSum f + columnSum (fun u => f u 0) + insideSum f ≤ _
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hX hY

def approved (C : Caps) (e a d : Entry) (x : ℕ) (bad : List ℕ) :=
  decide (x < 140) && ((decodeV16 x).1 == (decodeV16 e.key).1) &&
  ((decodeV16 27).2 == (decodeV16 e.key).2) &&
  decide (e.g = 1719 ∨ e.g = 1775) && decide (plane e.tag < 39) &&
  agrees e a x x 0 && agrees e d x x 1 &&
  over e (extraAmount C e a x 0) (extraAmount C e d x 1) bad

def keepExtra (C : Caps) (I : TableOfEntries) (e : Entry) (r : Route26) : List ℕ :=
  match pick I r.1, pick I (r.1+1) with
  | some a, some d =>
    if approved C e a d r.2.1 r.2.2.2 then r.2.2.2 else List.range 280
  | _, _ => List.range 280

theorem fallback {I : TableOfEntries} {C : Caps} (hp : Paid C) (hs : Splits I)
    {e : Entry} (he : Valid true e) {r : Route26} (q : Quad)
    (h : quadIndex q ∉ keepExtra C I e r) : Due e q := by
  have hi := List.mem_range.mpr (quadIndex_lt q)
  unfold keepExtra at h
  cases h0 : pick I r.1 with
  | none => simp only [h0,hi,not_true_eq_false] at h
  | some a =>
    cases h1 : pick I (r.1+1) with
    | none => simp only [h0,h1,hi,not_true_eq_false] at h
    | some d =>
      simp only [h0,h1] at h
      by_cases h2 : approved C e a d r.2.1 r.2.2.2 = true
      · rw [if_pos h2] at h
        simp only [approved,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h2
        obtain ⟨⟨⟨⟨⟨⟨⟨ux,tx⟩,ty⟩,hc⟩,ht⟩,ha⟩,hd⟩,hop⟩ := h2
        have haux : e.aux < 140 := he.2.1
        apply le_trans _ (over_sound haux hop q h)
        refine Nat.add_le_add (Nat.le_refl _) ?_
        split
        · next hb => exact extraSource hp hs h0 ux tx ty hc ht ha q (Fin.ext hb)
        · next hb => exact extraSource hp hs h1 ux tx ty hc ht hd q (by omega)
      · rw [if_neg h2] at h
        exact False.elim (h hi)

def keep (C : Caps) (X : Entry → Route26) (I : TableOfEntries) (e : Entry) (r : Route26) :=
  if r.2.1 == 140 then keepExtra C I e (X e) else r.2.2.2
def leftJobs (C : Caps) (X : Entry → Route26) (I A : TableOfEntries) (R : List (List Route26)) :=
  (A.zip R).flatMap fun z => (z.1.zip z.2).flatMap fun p =>
    (keep C X I p.1 p.2).map fun k => (p.1,decodeQ16 k)

lemma outsideLeft {I A : TableOfEntries} {R : List (List Route26)}
    {C : Caps} {X : Entry → Route26} (hp : Paid C) (hs : Splits I) (hg : AllGood I A R)
    {xs : List Entry} (hx : xs ∈ A) {e : Entry} (he : e ∈ xs)
    (hv : Valid true e) (q : Quad) (hn : (e,q) ∉ leftJobs C X I A R) : Due e q := by
  obtain ⟨rs,hr,hrg⟩ := batch_record hg hx
  obtain ⟨r,h0,h1⟩ := entry_record hrg he
  have hu : quadIndex q ∉ keep C X I e r := by
    intro h
    apply hn
    exact List.mem_flatMap.mpr ⟨(xs,rs),hr,List.mem_flatMap.mpr ⟨(e,r),h0,
      List.mem_map.mpr ⟨quadIndex q,h,congrArg (fun p => (e,p)) (decode_index q)⟩⟩⟩
  unfold keep at hu
  split at hu
  · exact fallback hp hs hv q hu
  · next h =>
    apply discount hs hv h1 q
    exact fun a => hu (a.resolve_left (fun u => h (beq_iff_eq.mpr u)))

theorem viaLeft {I A : TableOfEntries} {R : List (List Route26)}
    {C : Caps} {X : Entry → Route26} (hp : Paid C) (hex : Exhaustive I) (hi : Certified I false)
    (hc : Certified A true) (hl : ∀ xs ∈ I, GeometricBlock A xs)
    (hk : ∀ xs ∈ A, ∀ e ∈ xs, CornerBound e) (hg : AllGood I A R)
    (hs : Splits I) (h : ∀ p ∈ leftJobs C X I A R, Due p.1 p.2) : InitialBills := by
  apply by_paid hex hi hs hl
  intro xs hx e he q
  apply payable (hk xs hx e he) q
  by_cases hm : (e,q) ∈ leftJobs C X I A R
  · exact h (e,q) hm
  · exact outsideLeft hp hs hg hx he (hc xs hx e he) q hm
end
end CommonCorner26
#print axioms CommonCorner26.viaLeft
