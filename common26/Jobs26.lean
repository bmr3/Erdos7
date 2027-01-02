import Drop26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
set_option Elab.async false

def names (r : Route26) := if r.2.1 == 140 then List.range 280 else r.2.2.2
def jobs (C : TableOfEntries) (R : List (List Route26)) :=
  (C.zip R).flatMap fun z => (z.1.zip z.2).flatMap fun p =>
    (names p.2).map fun k => (p.1,decodeQ16 k)

lemma entry_record {I : TableOfEntries} {xs : List Entry} {rs : List Route26}
    (hg : good I xs rs = true) {e : Entry} (he : e ∈ xs) :
    ∃ r, (e,r) ∈ xs.zip rs ∧ validRoute26 I e r = true := by
  induction xs generalizing rs with
  | nil => simp at he
  | cons a xs ih =>
    cases rs with
    | nil => simp [good] at hg
    | cons r rs =>
      rw [good,Bool.and_eq_true] at hg
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp he with rfl|hx
      · exact ⟨r,List.mem_cons_self,hg.1⟩
      · obtain ⟨s,hs,hh⟩ := ih hg.2 hx
        exact ⟨s,List.mem_cons_of_mem _ hs,hh⟩

lemma batch_record {I C : TableOfEntries} {R : List (List Route26)}
    (hg : AllGood I C R) {xs : List Entry} (hx : xs ∈ C) :
    ∃ rs, (xs,rs) ∈ C.zip R ∧ good I xs rs = true := by
  induction C generalizing R with
  | nil => simp at hx
  | cons ys zs ih =>
    cases R with
    | nil => simp [AllGood] at hg
    | cons r rs =>
      rw [AllGood] at hg
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp hx with rfl|hh
      · exact ⟨r,List.mem_cons_self,hg.1⟩
      · obtain ⟨s,hs,h⟩ := ih hg.2 hh
        exact ⟨s,List.mem_cons_of_mem _ hs,h⟩

lemma outside {I C : TableOfEntries} {R : List (List Route26)}
    (hs : Splits I) (hg : AllGood I C R)
    {xs : List Entry} (hx : xs ∈ C) {e : Entry} (he : e ∈ xs)
    (hv : Valid true e) (q : Quad) (hn : (e,q) ∉ jobs C R) : Due e q := by
  obtain ⟨rs,hr,hrg⟩ := batch_record hg hx
  obtain ⟨r,h0,h1⟩ := entry_record hrg he
  apply discount hs hv h1 q
  intro ha
  have hu : quadIndex q ∈ names r := by
    unfold names
    split
    · exact List.mem_range.mpr (quadIndex_lt q)
    · next h => exact ha.resolve_left (fun u => h (beq_iff_eq.mpr u))
  apply hn
  exact List.mem_flatMap.mpr ⟨(xs,rs),hr,List.mem_flatMap.mpr ⟨(e,r),h0,
    List.mem_map.mpr ⟨quadIndex q,hu,congrArg (fun p => (e,p)) (decode_index q)⟩⟩⟩

lemma via_jobs {I C : TableOfEntries} {R : List (List Route26)}
    (hex : Exhaustive I) (hi : Certified I false)
    (hc : Certified C true) (hl : ∀ xs ∈ I, GeometricBlock C xs)
    (hk : ∀ xs ∈ C, ∀ e ∈ xs, CornerBound e) (hg : AllGood I C R)
    (hs : Splits I) (h : ∀ p ∈ jobs C R, Due p.1 p.2) : InitialBills := by
  apply by_paid hex hi hs hl
  intro xs hx e he q
  apply payable (hk xs hx e he) q
  by_cases hm : (e,q) ∈ jobs C R
  · exact h (e,q) hm
  · exact outside hs hg hx he (hc xs hx e he) q hm
end
end CommonCorner26
#print axioms CommonCorner26.via_jobs
