import Finite16

/-! Both 12 × 9 tests depend only on the finite price table. Each base
load is at most 32 and each increment is at most 108. These bounds apply
before taking maxima over placements and minima over the two estimates. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 6500
variable {F : Frame} {A : PriceArrays} {B M : ℕ} {W : Rule} {b : SlopeCaps16}
    {P Q : Price} {x : Grid → ℕ} {u v t : ℕ}

def Agree16 (P Q : Price) : Prop := ∀ z n, n < 200 → P z n = Q z n

lemma extend_agree16 (P : Price) (B : ℕ) : Agree16 (extendPrice16 P B) P :=
  fun z _ hn => extendPrice16_lt _ _ z hn

lemma Agree16.weighted_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140) (u v : ℕ) :
    Agree16 (weighted S s k P u v) (weighted S s k Q u v) := by
  intro z n hn
  simp only [weighted,scale,h z n hn]

lemma Agree16.value_eq (h : Agree16 P Q) (F : Frame) (hx : ∀ z, x z ≤ 32) :
    value F P x = value F Q x := by
  exact sum_congr rfl fun z _ => h z _ ((hx z).trans_lt (by decide))

lemma Agree16.jump_eq (h : Agree16 P Q) (hx : ∀ z, x z ≤ 32) (ht : t ≤ 108) :
    jump P x t = jump Q x t := by
  funext z
  have hz := hx z
  rw [jump,jump,h z (x z + t) (by omega),h z (x z) (by omega)]

lemma Agree16.gain_eq (h : Agree16 P Q) (F : Frame) (hx : ∀ z, x z ≤ 32) (ht : t ≤ 108) :
    gain F P x t = gain F Q x t := by
  rw [gain,gain,h.jump_eq hx ht]

lemma inc_le16 (hu : u < 12) (hv : v < 9) : (u+1)*(v+1) ≤ 108 :=
  Nat.mul_le_mul (show u+1 ≤ 12 by omega) (show v+1 ≤ 9 by omega)

lemma Agree16.candidate_eq (h : Agree16 P Q) (F : Frame) (i : Fin 2)
    (hu : u < 12) (hv : v < 9) : candidate F P i u v = candidate F Q i u v := by
  funext r
  have hx : ∀ z, base F i u v r z ≤ 32 := by
    intro z
    unfold base
    split_ifs <;> omega
  simp only [candidate,h.value_eq F hx,h.gain_eq F hx (inc_le16 hu hv)]

lemma Agree16.secondary_eq (h : Agree16 P Q) (F : Frame) (q : Quad)
    (hu : u < 12) (hv : v < 9) (y : Grid) :
    secondary F P q u v y = secondary F Q q u v y := by
  funext r
  have hx : ∀ z, restLoad F q u v r z ≤ 32 := by
    intro z
    have hs := q.score_le F z
    unfold restLoad
    split_ifs <;> omega
  have hi := inc_le16 hu hv
  have ha : (u+1)*(v+1)-1 ≤ 108 := by omega
  have hb : 1+((u+1)*(v+1)-1) ≤ 108 := by omega
  simp only [secondary,h.value_eq F hx,h.jump_eq hx hb,h.jump_eq hx (show 1 ≤ 108 by decide),
    h.gain_eq F hx ha]

lemma Agree16.first_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140)
    (q : Quad) (hu : u < 12) (hv : v < 9) :
    OddCoverInteger.first S s k P q u v = OddCoverInteger.first S s k Q q u v := by
  simp only [OddCoverInteger.first,coarse,(h.weighted_eq S s k u v).candidate_eq F q.1 hu hv]

lemma Agree16.second_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140)
    (q : Quad) (hu : u < 12) (hv : v < 9) (y : Grid) :
    second S s k P q u v y = second S s k Q q u v y := by
  simp only [second,refined,(h.weighted_eq S s k u v).secondary_eq F q hu hv y]

lemma Agree16.firstSum_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140) (q : Quad) :
    firstSum S s 12 9 k P q = firstSum S s 12 9 k Q q := by
  unfold firstSum
  exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
    h.first_eq S s k q (mem_range.mp hu) (mem_range.mp hv)

lemma Agree16.secondSum_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140) (q : Quad) :
    secondSum S s 12 9 k P q = secondSum S s 12 9 k Q q := by
  unfold secondSum
  apply congrArg
  funext y
  exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
    h.second_eq S s k q (mem_range.mp hu) (mem_range.mp hv) y

lemma Agree16.cap_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140) :
    cap S s 12 9 k P = cap S s 12 9 k Q := by
  funext q
  rw [cap,cap,h.firstSum_eq S s k q,h.secondSum_eq S s k q]

lemma Agree16.peak_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140) :
    peakN S s 12 9 k P = peakN S s 12 9 k Q := by
  rw [peakN,peakN,h.cap_eq S s k]

lemma Agree16.higher_eq (h : Agree16 P Q) (S : Site F) (s : ℕ) (k : Fin 140) (o : Option Quad) :
    higher S s 12 9 k P o = higher S s 12 9 k Q o := by
  simp only [higher,h.peak_eq S s k,h.cap_eq S s k]

lemma billN_extend16 (S : Site F) (s : ℕ) (k : Fin 140) (A : PriceArrays) (b : SlopeCaps16)
    (M : ℕ) (j : Quad) (o : Option Quad) :
    billN S s 12 9 k (extendArrays16 A b) M j o = billN S s 12 9 k A M j o := by
  have he : ∀ t, peakN S s 12 9 k (extendPrice16 (A.rest t) (b.rest t)) =
      peakN S s 12 9 k (A.rest t) := fun t =>
    (extend_agree16 (A.rest t) (b.rest t)).peak_eq S s k
  simp only [billN,extendArrays16,(extend_agree16 A.low b.low).cap_eq S s k,
    (extend_agree16 A.high b.high).higher_eq S s k o,he]

lemma gate_extend16 (S : Site F) (s : ℕ) (j : Quad) (o : Option Quad) (A : PriceArrays)
    (b : SlopeCaps16) (w : Grid → ℕ) (M : ℕ) :
    gate S s j o (extendArrays16 A b) w M ↔ gate S s j o A w M := by
  simp only [gate,billN_extend16]

lemma Agree16.rawShort_eq (h : Agree16 P Q) (F : Frame) (q : Quad) (r : Places) :
    rawShort F 12 9 P q r = rawShort F 12 9 Q q r :=
  h.firstSum_eq (leadingSite F r) 0 (vertexCode r) q

lemma Agree16.rawPeak_eq (h : Agree16 P Q) (F : Frame) (r : Places) :
    rawPeak F 12 9 P r = rawPeak F 12 9 Q r := by
  simp only [rawPeak,h.rawShort_eq]

lemma baseCostN_extend16 (F : Frame) (A : PriceArrays) (b : SlopeCaps16) (M : ℕ) (j : Quad) :
    baseCostN F (extendArrays16 A b) M j = baseCostN F A M j := by
  funext r
  have he : ∀ t, rawPeak F 12 9 (extendPrice16 (A.rest t) (b.rest t)) r =
      rawPeak F 12 9 (A.rest t) r := fun t =>
    (extend_agree16 (A.rest t) (b.rest t)).rawPeak_eq F r
  simp only [baseCostN,rawPrior,extendArrays16,(extend_agree16 A.low b.low).rawShort_eq,
    (extend_agree16 A.high b.high).rawPeak_eq,he]

lemma baseGate_extend16 (F : Frame) (v : Places) (j : Quad) (A : PriceArrays)
    (b : SlopeCaps16) (M : ℕ) :
    baseGate F v j (extendArrays16 A b) M ↔ baseGate F v j A M := by
  simp only [baseGate,baseCostN_extend16]

theorem FiniteArrays16.prior (h : FiniteArrays16 F W A b 1000000000 M) {v : Places}
    {j : Quad} (hw : ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0)
    (hm : ∀ z ∈ F.active, W.mass z = 1) (hg : baseGate F v j A M) : Prior15 F v j :=
  prior_of_gate hw hm h.sound.1 h.sound.2 ((baseGate_extend16 F v j A b M).mpr hg)

theorem FiniteArrays16.paid (h : FiniteArrays16 F W A b 1000000000 M) (S : Site F)
    (s : ℕ) (j l : Quad) (o : Option Quad) {w : Grid → ℕ}
    (ho : o = some l ∨ o = none) (hw : Weighs F W w) (hs : Observes F W j l)
    (hg : gate S s j o A w M) : Paid15 S j l :=
  paid_of_gate S s j l o ho hw hs h.sound.1 h.sound.2
    ((gate_extend16 S s j o A b w M).mpr hg)

end
end OddCoverCoarse
#print axioms OddCoverCoarse.FiniteArrays16.prior
#print axioms OddCoverCoarse.FiniteArrays16.paid
