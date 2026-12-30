import Rules16

/-! Factor the remaining assertions into one table of fixed rates and
integer comparisons on the covered records. Every rule has its actual
scores and weights before the residual vertex is quantified. -/
namespace OddCoverSummary
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverInteger OddCoverSecondary OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
attribute [local irreducible] coarseRows middleRows ordinaryRows
variable {T : TableRates}

def initialTest (T : TableRates) (F : Frame) (v : Places) (j : Quad) (b u : ℕ) :=
  let W := basicRule F j b mainW main_small
  ∀ t, 120000 * fastBlend v t (baseCostN F (priceTable W mainW T) (massTable T {1}) j)
    ≤ u * fastBlend v t (reserveN F)

def directTest (T : TableRates) (F : Frame) (v : Places) (j : Quad) (u b : ℕ) :=
  ∃ (w : Weights16) (h : smallW w) (I : Finset (Fin 3)), UsesKnobs F w I ∧
  ∀ D : Site F, (D.row,D.col,D.bl) = v → ∀ r : Places,
    b ≤ OddCoverInteger.reserve D 0 (totalW w) r ∧
    120000 * billN D 0 12 9 (vertexCode r)
        (priceTable (basicRule F j 1 w h) w T) (massTable T I) j none ≤
      u * OddCoverInteger.reserve D 0 (totalW w) r

def priceTest (T : TableRates) (tag x : ℕ) : Prop :=
  let k := idx x
  let F := frame16 k.1
  let v := decodeV16 k.2.2
  let j := decodeQ16 k.2.1
  if tag = 0 then initialTest T F v j (discount x) (ceiling x)
  else directTest T F v j (ceiling x) (fund x)

def leafTest (T : TableRates) : Prop :=
  ∀ (D : Site F16) (hd : (D.row,D.col,D.bl) = decodeV16 47)
    (j : ℕ) (_ : j = 11 ∨ j = 151 ∨ j = 207) (p : Quad)
    (r : Record) (e : Entry) (w : ℕ)
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) (quadCode p).val r e w),
    let W := selector16 r (match_of_choice hd H) H.valid (decodeQ16 j) p
    ∃ I, UsesKnobs F16 (leafW e) I ∧
      recordGate D r e j p (priceTable W (leafW e) T) (massTable T I)

structure Checks16 (T : TableRates) : Prop where
  initial : ∀ x ∈ coarseRows, priceTest T 0 x
  middle : ∀ x ∈ middleRows, priceTest T 1 x
  ordinary : ∀ x ∈ ordinaryRows, priceTest T 2 x
  secondary : leafTest T

lemma initial_sound (ha : ∀ r, Accuracy r (T r)) (F : Frame) (v : Places)
    (j : Quad) (b u : ℕ) (ht : initialTest T F v j b u) : InitialBound F v j u := by
  have hi : UsesKnobs F mainW {1} := by
    intro z _ k hk
    simp only [mem_singleton] at hk
    simp [mainW,hk]
  obtain ⟨hp,hc⟩ := (basic_match F j b mainW main_small).table hi ha
  refine ⟨_,_,_,fun z _ => basic_obs _ _ _ _ _ z,?_,hp,hc,ht⟩
  intro z hz
  rw [basic_weighs _ _ _ _ _ z hz,main_total]
  norm_num

lemma direct_sound (ha : ∀ r, Accuracy r (T r)) (F : Frame) (v : Places)
    (j : Quad) (u b : ℕ) (ht : directTest T F v j u b) : LaterBound F v j u b := by
  obtain ⟨w,h,I,hi,hg⟩ := ht
  obtain ⟨hp,hc⟩ := (basic_match F j 1 w h).table hi ha
  intro D hd
  refine ⟨_,_,_,_,basic_weighs F j 1 w h,?_,hp,hc,hg D hd⟩
  intro l z _
  exact ⟨(basic_obs _ _ _ _ _ z).1,(basic_obs _ _ _ _ _ z).2.le.trans (Nat.zero_le _)⟩

lemma price_sound (ha : ∀ r, Accuracy r (T r)) {tag x : ℕ}
    (h : priceTest T tag x) : UpperRow tag x := by
  simp only [priceTest,UpperRow] at h ⊢
  split_ifs at h ⊢
  · exact initial_sound ha _ _ _ _ _ h
  · exact direct_sound ha _ _ _ _ _ h

lemma leaf_sound (ha : ∀ r, Accuracy r (T r)) (h : leafTest T) : LeafGate16 := by
  intro D hd j hj p r e w H
  obtain ⟨I,hi,hg⟩ := h D hd j hj p r e w H
  obtain ⟨hp,hc⟩ := (leaf_match (match_of_choice hd H) H.valid (decodeQ16 j) p).table hi ha
  exact ⟨_,_,hp,hc,hg⟩

theorem spatial_of_checks (ha : ∀ r, Accuracy r (T r)) (h : Checks16 T) : Spatial16 :=
  ⟨fun x hx => price_sound ha (h.initial x hx),
    fun x hx => price_sound ha (h.middle x hx),
    fun x hx => price_sound ha (h.ordinary x hx),leaf_sound ha h.secondary⟩

theorem rank_ten_of_checks (ha : ∀ r, Accuracy r (T r)) (h : Checks16 T)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_spatial (spatial_of_checks ha h) c

end
end OddCoverSummary
#print axioms OddCoverSummary.spatial_of_checks
#print axioms OddCoverSummary.rank_ten_of_checks
#check OddCoverSummary.rank_ten_of_checks
