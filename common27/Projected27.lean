import Schedule27
namespace Common27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset Masked26 CommonCorner26
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000
set_option Elab.async false

def proposed : List Entry → List Route26 → List (List ℕ) → List Job
 | e::es,r::rs,ks => ((ks.headD []).map fun k => (e,r,k)) ++ proposed es rs ks.tail
 | _,_,_ => []

def checkList (I : TableOfEntries) (P : Cases) :
    List Entry → List Route26 → List Helps → List (List ℕ) → Bool
 | e::es,r::rs,ds,ks => (keep27 I P e r (ds.headD []) == ks.headD []) &&
      checkList I P es rs ds.tail ks.tail
 | _,_,_,_ => true

abbrev Group := Batch × List (List ℕ)
def confirm (I : TableOfEntries) (P : Cases) (g : Group) :=
  checkList I P g.1.1 g.1.2.1 g.1.2.2 g.2

def published (g : Group) := proposed g.1.1 g.1.2.1 g.2

lemma listEq {I : TableOfEntries} {P : Cases}
    {xs : List Entry} {rs : List Route26} {ds : List Helps} {ks : List (List ℕ)}
    (h : checkList I P xs rs ds ks = true) :
    perBatch I P xs rs ds = proposed xs rs ks := by
  induction xs generalizing rs ds ks with
  | nil => simp [perBatch,proposed]
  | cons a xs ih =>
    cases rs with
    | nil => simp [perBatch,proposed]
    | cons r rs =>
      rw [checkList,Bool.and_eq_true,beq_iff_eq] at h
      rw [perBatch,proposed,h.1,ih h.2]

lemma byPublished {P : Cases} {G : List Group}
    (ha : G.map (fun g => source g.1) = CommonData.zip routes) (hp : Sound P)
    (ok : ∀ g ∈ G, confirm IndependentData P g = true)
    (hs : Splits IndependentData)
    (h : ∀ j ∈ G.flatMap published, Owed j) : InitialBills := by
  apply byJobs (S:=G.map Prod.fst) (by simpa only [List.map_map,Function.comp_def] using ha) hp hs
  intro j hj
  obtain ⟨s,hg,hh⟩ := List.mem_flatMap.mp hj
  obtain ⟨g,hm,rfl⟩ := List.mem_map.mp hg
  have he : runBatch IndependentData P g.1 = published g := listEq (ok g hm)
  rw [he] at hh
  exact h j (List.mem_flatMap.mpr ⟨g,hm,hh⟩)

end
end Common27
#print axioms Common27.byPublished
