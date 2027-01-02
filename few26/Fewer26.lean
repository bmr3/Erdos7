import Cut26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset Masked26
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 36000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns OddCoverSum21.select additions

lemma oneDue {I : TableOfEntries} (hs : Splits I)
    {e : Entry} {r : Route26} {k : ℕ} (h : discountOne I e r k = true) :
    Due e (decodeQ16 k) := by
  unfold discountOne at h
  cases h₀ : quickChoice e.g e.key k with
  | none => simp [h₀] at h
  | some i =>
    cases h₁ : additions[i]? with
    | none => simp [h₀,h₁] at h
    | some z =>
      cases h₂ : pick I (r.1 + (decodeQ16 k).1.val) with
      | none => simp [h₀,h₁,h₂] at h
      | some a =>
        simp only [h₀,h₁,h₂,clears,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,tx⟩,ty⟩,tj⟩,ha⟩,hg⟩,hq⟩,hpay⟩ := h
        have hz := List.all_eq_true.mp accepted_all z (List.mem_of_getElem? h₁)
        simp only [accepted,hq,hg,Bool.and_eq_true] at hz
        exact (Nat.add_le_add (Nat.le_refl _)
          (fromPoint (q:=decodeQ16 k) hs h₂ hx hy tx ty tj ha hz.1 hz.2)).trans hpay

lemma offFew {I A : TableOfEntries} {R : List (List Route26)}
    (hs : Splits I) (hg : AllGood I A R)
    {xs : List Entry} (hx : xs ∈ A) {e : Entry} (he : e ∈ xs)
    (hv : Valid true e) (q : Quad) (hn : (e,q) ∉ few I A R) : Due e q := by
  obtain ⟨rs,hr,hrg⟩ := batch_record hg hx
  obtain ⟨r,h0,h1⟩ := entry_record hrg he
  by_cases h2 : discountOne I e r (quadIndex q) = true
  · have h := oneDue hs h2
    rwa [decode_index] at h
  have hu : quadIndex q ∉ keep verifiedCaps extraWitness I e r := by
    intro h
    apply hn
    have hf : quadIndex q ∈ (keep verifiedCaps extraWitness I e r).filter
         (fun k => !(discountOne I e r k)) := List.mem_filter.mpr ⟨h,by simp [h2]⟩
    exact List.mem_flatMap.mpr ⟨(xs,rs),hr,List.mem_flatMap.mpr ⟨(e,r),h0,
      List.mem_map.mpr ⟨quadIndex q,hf,congrArg (fun p => (e,p)) (decode_index q)⟩⟩⟩
  unfold keep at hu
  split at hu
  · exact fallback caps_paid hs hv q hu
  · next h =>
    apply discount hs hv h1 q
    exact fun a => hu (a.resolve_left (fun u => h (beq_iff_eq.mpr u)))

def Fewer : Prop := ∀ p ∈ newJobs, Due p.1 p.2

theorem initial_fewer (hs : Splits IndependentData) (hr : Fewer) : InitialBills := by
  apply by_paid allPlans allIndependent hs checked
  intro xs hx e he q
  apply payable (all_corners xs hx e he) q
  by_cases hm : (e,q) ∈ newJobs
  · exact hr (e,q) hm
  · exact offFew hs certs hx he (allCommon xs hx e he) q hm

theorem outside_fewer (hs : Splits IndependentData)
    {xs : List Entry} (hx : xs ∈ CommonData) {e : Entry} (he : e ∈ xs)
    (q : Quad) (hq : (e,q) ∉ newJobs) :
    markedBill e.g (primary e.tag e.g e.key) q ≤ allowance e.tag e.g e.aux :=
  payable (all_corners xs hx e he) q (offFew hs certs hx he (allCommon xs hx e he) q hq)

end
end CommonCorner26
#print axioms CommonCorner26.initial_fewer
#print axioms CommonCorner26.outside_fewer
