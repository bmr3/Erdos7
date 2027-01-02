import Projected27
import VerticalCredit27
import VerticalBook27

/-! A missing candidate, an unmatched key, and a failed arithmetic
comparison all retain the corresponding job. -/
namespace Common27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverSymmetry25
open Vertical27 CommonCorner26
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 42000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price OddCoverGroups.frame16 prices

abbrev Banks := List (List Vertical27.Test)
def CertifiedBanks (V : Banks) := ∀ l ∈ V, l.all (Vertical27.good prices) = true
def selectTest (V : Banks) (i : ℕ) := (V[i/4]?).bind (fun l => l[i%4]?)

lemma selected {V : Banks} (hc : CertifiedBanks V)
    {w : Vertical27.Test} {i : ℕ} (h : selectTest V i = some w) :
    Vertical27.good prices w = true := by
  unfold selectTest at h
  cases hx : V[i/4]? with
  | none => simp [hx] at h
  | some l =>
    rw [hx,Option.bind_some] at h
    exact List.all_eq_true.mp (hc l (List.mem_of_getElem? hx)) _ (List.mem_of_getElem? h)

def vet (I : TableOfEntries) (V : Banks) (j : Job) (i : ℕ) :=
  if i == 65535 then false else
  let q := decodeQ16 j.2.2
  let r := j.2.1
  match selectTest V i, pick I (r.1 + q.1.val) with
  | some w, some a => applicable w j.1 a r.2.1 r.2.2.1 q
  | _, _ => false

lemma vet_due {I : TableOfEntries} (hs : Splits I)
    {V : Banks} (hc : CertifiedBanks V) {j : Job} {i : ℕ}
    (h : vet I V j i = true) : Owed j := by
  unfold vet at h
  by_cases hi : i == 65535
  · simp [hi] at h
  rw [if_neg hi] at h
  cases h₁ : selectTest V i with
  | none => simp [h₁] at h
  | some w =>
    cases h₂ : pick I (j.2.1.1 + (decodeQ16 j.2.2).1.val) with
    | none => simp [h₁,h₂] at h
    | some a =>
      simp only [h₁,h₂] at h
      exact applyCredit (selected hc h₁) priceValid hs h₂ h

def after (I : TableOfEntries) (V : Banks) : List Job → List ℕ → List Job
  | [],_ => []
  | j::js,[] => j::js
  | j::js,i::is => if vet I V j i then after I V js is else j::after I V js is

lemma after_ok {I : TableOfEntries} (hs : Splits I) {V : Banks} (hc : CertifiedBanks V)
    {js : List Job} {is : List ℕ} {j : Job} (hj : j ∈ js) :
    j ∈ after I V js is ∨ Owed j := by
  induction js generalizing is with
  | nil => simp at hj
  | cons a as ih =>
    cases is with
    | nil => exact Or.inl hj
    | cons i is =>
      rw [after]
      by_cases h : vet I V a i = true
      · rw [if_pos h]
        rcases List.mem_cons.mp hj with rfl|hh
        · exact Or.inr (vet_due hs hc h)
        · exact ih (is:=is) hh
      · rw [if_neg h]
        rcases List.mem_cons.mp hj with rfl|hh
        · exact Or.inl List.mem_cons_self
        · exact (ih (is:=is) hh).imp_left (List.mem_cons_of_mem _)

abbrev Strip := Common27.Group × List ℕ
def obligations (V : Banks) (s : Strip) :=
  after IndependentData V (published s.1) s.2

lemma via_vertical {P : Cases} {G : List Common27.Group}
    (ha : G.map (fun g => source g.1) = CommonData.zip routes) (hp : Sound P)
    (ok : ∀ g ∈ G, confirm IndependentData P g = true)
    {S : List Strip} (he : S.map Prod.fst = G)
    {V : Banks} (hc : CertifiedBanks V) (hs : Splits IndependentData)
    (h : ∀ j ∈ S.flatMap (obligations V), Owed j) : InitialBills := by
  apply byPublished ha hp ok hs
  intro j hj
  obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp hj
  rw [← he] at hg
  obtain ⟨s,h0,rfl⟩ := List.mem_map.mp hg
  rcases after_ok (is:=s.2) hs hc hm with hu|hu
  · exact h _ (List.mem_flatMap.mpr ⟨s,h0,hu⟩)
  · exact hu

end
end Common27
#print axioms Common27.via_vertical
