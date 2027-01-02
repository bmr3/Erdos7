import Mass27

/-! Compare the original integer invoices and the extracted tariffs on all
active cells. Neither the mark nor the spatial bound is a premise here. -/
namespace OddCoverIntegration27
open Finset OddCoverShape OddCoverGroups OddCoverSlots OddCoverCoarse OddCoverInteger
open OddCoverSummary OddCoverBridge26 OddCoverSymmetry25 OddCoverLater25
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000
set_option Elab.async false

lemma read_vertex (t : Places) : decodeV16 (vertexCode t).val = t := by
  obtain ⟨i,y⟩ := t
  rw [vertexCode_val]
  exact OddCoverReplay25.decode_address (i,y)

lemma flag_at {F : Frame} (P : Prop) [Decidable P] {a z : Grid}
    (ha : a ∈ F.active) (hz : z ∈ F.active) :
    ((if P then F.idx a else 17) = F.idx z) ↔ P ∧ a = z := by
  by_cases h : P
  · simp [h, show F.idx a = F.idx z ↔ a = z from
      ⟨F.idx_inj ha hz,congrArg F.idx⟩]
  · simp [h,(F.idx_lt z hz).ne']

lemma factors {F : Frame} {e : OddCoverReserve.Entry} {S : Site F} {s : ℕ}
    (h : S.Matches s e) (hf : frame16 e.shape = F)
    (t : Places) (u v : ℕ) {z : Grid} (hz : z ∈ F.active) :
    OddCoverTail26.factor e (vertexCode t).val u v z =
      numX (x6 S s z t.1) u * numY (y20 S s z t.2) v := by
  have hi : OddCoverTail26.index e.shape z = F.idx z := h.1.symm ▸ index_eq F hz
  simp only [OddCoverTail26.factor,h.2.1,read_vertex,hf,hi,h.2.2.1,h.2.2.2,
    flag_at _ S.inX hz,flag_at _ S.inY hz,x6,y20]
  rfl

def historical {F : Frame} (S : Site F) (s : ℕ) (t : Places)
    (A : PriceArrays) (M : ℕ) : WeightedBills where
  low := weighted S s (vertexCode t) A.low
  high := weighted S s (vertexCode t) A.high
  rest r := weighted S s (vertexCode t) (A.rest r)
  tail := tailBill F.active.card 12 9 M

lemma bill_def {g : ℕ} (S : Site (frame16 (g/560))) (s : ℕ) (t : Places)
    (A : PriceArrays) (M : ℕ) (q : Quad) (o : Option Quad) :
    billN S s 12 9 (vertexCode t) A M q o = weightedCost g (historical S s t A M) q o := by
  cases o <;> rfl

lemma transfer {g : ℕ} {P Q : WeightedBills}
    (h₁ : Agree g P.low Q.low) (h₂ : Agree g P.high Q.high)
    (h₃ : ∀ r, Agree g (P.rest r) (Q.rest r)) (ht : P.tail = Q.tail)
    (q : Quad) (o : Option Quad) : weightedCost g P q o = weightedCost g Q q o := by
  have h₄ : (∑ r, peak g (P.rest r)) = ∑ r, peak g (Q.rest r) :=
    sum_congr rfl fun r _ => agree_peak (h₃ r)
  cases o <;> simp only [weightedCost,agree_best h₁,agree_peak h₂,agree_best h₂,h₄,ht]

theorem bill_match {F : Frame} (g : ℕ) (hg : frame16 (g/560) = F)
    {e : OddCoverReserve.Entry} {S : Site F} {s : ℕ} (hs : S.Matches s e)
    (hf : frame16 e.shape = F) (w : Weights16) (W : Rule)
    (hw : ∀ z ∈ F.active, ∀ k, w z k = e.w (F.idx z) k.val)
    (hx : ∀ z ∈ F.active, (W.x z).val = xval e z)
    (hy : ∀ z ∈ F.active, (W.y z).val = yval e z)
    (t : Places) (q : Quad) (o : Option Quad) :
    billN S s 12 9 (vertexCode t) (priceTable W w rates16)
        (massTable rates16 (OddCoverVectors.used F w)) q o =
      weightedCost g (expanded e (vertexCode t).val) q o := by
  subst F
  have hw' (z : Grid) (hz : z ∈ (frame16 (g/560)).active) :
      w z = weight e z := by
    funext k
    rw [hw z hz,weight,hs.1,index_eq _ hz]
  rw [bill_def]
  refine transfer ?_ ?_ ?_ (tail_eq _ e w hs.1 hw) q o
  · intro u _ v _ z hz n _
    simp only [historical,expanded,OddCoverTail26.weigh,factors hs hf t u v hz,
      priceTable,weighted,scale,Equiv.symm_apply_apply,firstPrice,firstHinges,Hinges.cost,hw' z hz]
    rfl
  · intro u _ v _ z hz n _
    simp only [historical,expanded,OddCoverTail26.weigh,factors hs hf t u v hz,
      priceTable,weighted,scale,Equiv.symm_apply_apply,firstPrice,firstHinges,Hinges.cost,hw' z hz]
    rfl
  · intro r u _ v _ z hz n _
    simp only [historical,expanded,OddCoverTail26.weigh,factors hs hf t u v hz,priceTable,
      weighted,scale,Equiv.symm_apply_apply,Hinges.cost,Rates.prices,multiplier7,hw' z hz,hx z hz,hy z hz]
    rfl

end
end OddCoverIntegration27
#print axioms OddCoverIntegration27.bill_match
