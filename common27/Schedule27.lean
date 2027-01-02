import Fewer26

/-! Jobs retain the independent route so later refinements can reuse the row
and column certificates without looking them up by the stamp of the entry. -/
namespace Common27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset Masked26 CommonCorner26
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 36000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns OddCoverSum21.select IndependentData CommonData routes

abbrev Cases := List (List Masked26.Case)
abbrev Helps := List (ℕ × ℕ)
abbrev Batch := List Entry × List Route26 × List Helps
abbrev Job := Entry × Route26 × ℕ
def Owed (j : Job) := Due j.1 (decodeQ16 j.2.2)

def lookup (P : Cases) (i : ℕ) := (P[i/100]?).bind fun row => row[i%100]?
def test (I : TableOfEntries) (P : Cases) (e : Entry) (r : Route26) (p : ℕ × ℕ) :=
  let q := decodeQ16 p.1
  match lookup P p.2, pick I (r.1 + q.1.val) with
  | some z, some a => clears e a r.2.1 r.2.2.1 q z
  | _, _ => false

def shrink (F : ℕ × ℕ → Bool) (d : Helps) (ks : List ℕ) :=
  if d.all F then ks.filter (fun k => !((d.map Prod.fst).contains k)) else ks

lemma shrink_sound {F : ℕ × ℕ → Bool} {d : Helps} {ks : List ℕ}
    {k : ℕ} (hk : k ∈ ks) :
    k ∈ shrink F d ks ∨ ∃ z, F z = true ∧ z.1 = k := by
  unfold shrink
  split
  · next hl =>
    by_cases hm : k ∈ d.map Prod.fst
    · obtain ⟨z,hz,hq⟩ := List.mem_map.mp hm
      exact Or.inr ⟨z,List.all_eq_true.mp hl z hz,hq⟩
    · exact Or.inl (List.mem_filter.mpr ⟨hk,by simp [hm]⟩)
  · exact Or.inl hk

def keep27 (I : TableOfEntries) (P : Cases) (e : Entry) (r : Route26) (d : Helps) :=
  shrink (test I P e r) d (keep verifiedCaps extraWitness I e r)

def perBatch (I : TableOfEntries) (P : Cases) :
    List Entry → List Route26 → List Helps → List Job
  | e::es,r::rs,ds =>
      ((keep27 I P e r (ds.headD [])).map fun k => (e,r,k)) ++ perBatch I P es rs ds.tail
  | _,_,_ => []

def runBatch (I : TableOfEntries) (P : Cases) (s : Batch) := perBatch I P s.1 s.2.1 s.2.2
def Sound (P : Cases) := ∀ xs ∈ P, xs.all accepted = true

lemma fetch {P : Cases} (hp : Sound P) {i : ℕ} {z : Masked26.Case}
    (h : lookup P i = some z) : accepted z = true := by
  unfold lookup at h
  cases h₀ : P[i/100]? with
  | none => simp [h₀] at h
  | some row =>
    rw [h₀,Option.bind_some] at h
    exact List.all_eq_true.mp (hp row (List.mem_of_getElem? h₀)) z (List.mem_of_getElem? h)

lemma valid_drop {I : TableOfEntries} {P : Cases} (hp : Sound P) (hs : Splits I)
    {e : Entry} {r : Route26} {p : ℕ × ℕ} (h : test I P e r p = true) :
    Due e (decodeQ16 p.1) := by
  unfold test at h
  cases h₁ : lookup P p.2 with
  | none => simp [h₁] at h
  | some z =>
    cases h₂ : pick I (r.1 + (decodeQ16 p.1).1.val) with
    | none => simp [h₁,h₂] at h
    | some a =>
      simp only [h₁,h₂,clears,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,tx⟩,ty⟩,tj⟩,ha⟩,hg⟩,hq⟩,hpay⟩ := h
      have hz := fetch hp h₁
      simp only [accepted,hq,hg,Bool.and_eq_true] at hz
      exact (Nat.add_le_add (Nat.le_refl _)
        (fromPoint (q:=decodeQ16 p.1) hs h₂ hx hy tx ty tj ha hz.1 hz.2)).trans hpay

lemma batchWitness {I : TableOfEntries} {P : Cases} {xs : List Entry}
    {rs : List Route26} {ds : List Helps} {e : Entry} (he : e ∈ xs) (hg : good I xs rs = true) :
    ∃ r d, validRoute26 I e r = true ∧ ∀ k ∈ keep27 I P e r d, (e,r,k) ∈ perBatch I P xs rs ds := by
  induction xs generalizing rs ds with
  | nil => simp at he
  | cons a xs ih =>
    cases rs with
    | nil => simp [good] at hg
    | cons r rs =>
      rw [good,Bool.and_eq_true] at hg
      rcases List.mem_cons.mp he with rfl|hx
      · refine ⟨r,ds.headD [],hg.1,?_⟩
        intro k hk
        rw [perBatch]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
      · obtain ⟨s,d,hs,hw⟩ := ih (ds:=ds.tail) hx hg.2
        refine ⟨s,d,hs,?_⟩
        intro k hk
        rw [perBatch]
        exact List.mem_append_right _ (hw k hk)

lemma byBatch {I : TableOfEntries} {P : Cases} {xs : List Entry}
    {rs : List Route26} {ds : List Helps} {e : Entry} (he : e ∈ xs)
    (hg : good I xs rs = true) (hp : Sound P) (hs : Splits I) (hv : Valid true e)
    (q : Quad) (h : ∀ j ∈ perBatch I P xs rs ds, Owed j) : Due e q := by
  obtain ⟨r,d,hr,hw⟩ := batchWitness (ds:=ds) (P:=P) he hg
  by_cases hk : quadIndex q ∈ keep verifiedCaps extraWitness I e r
  · rcases shrink_sound (F:=test I P e r) (d:=d) hk with hu|⟨z,hz,hq⟩
    · have hd := h (e,r,quadIndex q) (hw (quadIndex q) hu)
      change Due e (decodeQ16 (quadIndex q)) at hd
      rwa [decode_index] at hd
    · have h₀ := valid_drop (e:=e) (r:=r) (p:=z) hp hs hz
      rw [hq,decode_index] at h₀
      exact h₀
  unfold keep at hk
  split at hk
  · exact fallback caps_paid hs hv q hk
  · next ha =>
    apply discount hs hv hr q
    exact fun a => hk (a.resolve_left (fun u => ha (beq_iff_eq.mpr u)))

def source (s : Batch) := (s.1,s.2.1)
theorem byJobs {P : Cases} {S : List Batch}
    (ha : S.map source = CommonData.zip routes) (hp : Sound P)
    (hs : Splits IndependentData)
    (h : ∀ j ∈ S.flatMap (runBatch IndependentData P), Owed j) : InitialBills := by
  apply by_paid allPlans allIndependent hs checked
  intro xs hx e he q
  apply payable (all_corners xs hx e he) q
  obtain ⟨rs,h0,hg⟩ := batch_record certs hx
  rw [← ha] at h0
  obtain ⟨⟨ys,ss,ds⟩,hy,heq⟩ := List.mem_map.mp h0
  simp only [source,Prod.mk.injEq] at heq
  obtain ⟨rfl,rfl⟩ := heq
  exact byBatch (ds:=ds) he hg hp hs (allCommon _ hx _ he) q
    (fun j hj => h j (List.mem_flatMap.mpr ⟨_,hy,hj⟩))

end
end Common27
#print axioms Common27.byJobs
