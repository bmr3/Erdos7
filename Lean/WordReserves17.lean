import MiddleFunds17
import OrdinaryFunds17
import Gate16
import Regimes16

/-! Read an integer reserve off the original word, with the matching
shape, vertex and observations. This equality does not use a cost bound. -/
namespace OddCoverVectors
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] ordinary rowsOrd vectorMain vectorMiddle
variable {F : Frame} {D : Site F} {s : ℕ} {e : OddCoverReserve.Entry} {w : ℕ}

lemma word_reserve (hm : D.Matches s e) (hv : Valid e w)
    (g : Grid → ℕ) (hg : ∀ z ∈ F.active, g z = e.weight (F.idx z)) (t : Places) :
    OddCoverInteger.reserve D s g t = OddCoverWords.funds (OddCoverWords.readAt (vertexCode t).val w) := by
  let W := tableRule hm hv (fun _ => 0) (fun _ => 0)
  have hw : Weighs F W g := by
    intro z hz
    rw [hg z hz]
    exact tableRule_mass hm hv _ _ _ hz
  have he : D.funds s W t.1 t.2 = supportMass w (vertexCode t) :=
    Site.funds_match hm hv _ _ _ _
  have hd : 120000 * D.funds s W t.1 t.2 =
      (gross D s g t : ℝ) - 1000 * (OddCoverMixed.cost s : ℝ) := by
    rw [Site.funds,mul_sub,mul_sum]
    refine congrArg₂ (· - ·) ?_ (by ring)
    rw [gross,Nat.cast_sum]
    refine sum_congr rfl fun z hz => ?_
    have hx : x6 D s z t.1 ≤ 6 := (x6_le ..).trans (by decide)
    have hy : y20 D s z t.2 ≤ 20 := (y20_le ..).trans (by decide)
    rw [hw z hz,x6_eq,y20_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_sub hy]
    push_cast
    ring
  rw [he,supportMass] at hd
  have h : gross D s g t = OddCoverWords.funds (OddCoverWords.readAt (vertexCode t).val w) +
      1000 * OddCoverMixed.cost s := by
    have ht : (gross D s g t : ℝ) = (OddCoverWords.funds
        (OddCoverWords.readAt (vertexCode t).val w) : ℝ) + 1000 * (OddCoverMixed.cost s : ℝ) := by
      linarith only [hd]
    exact_mod_cast ht
  rw [OddCoverInteger.reserve,h,Nat.add_sub_cancel]

lemma zip_valid (h : (e,w) ∈ ordinary.zip rowsOrd) :
    e.shape < 6 ∧ e.xi7 < 280 ∧ e.first < 140 ∧ e.h = 17 ∧ e.l = 17 ∧ Valid e w := by
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨he,hz⟩ := List.getElem?_zip_eq_some.mp hn
  obtain ⟨z,ha,_,hh,hl,_,hc,hj,hv,hw,hp⟩ := batch_sound ordinary_ok n e he
  have : z = w := Option.some.inj (ha.symm.trans hz)
  subst z
  exact ⟨hc,hj,hv,hh,hl,unpack hc hh hl hw hp⟩

def Source (a : Entry) (e : OddCoverReserve.Entry) (w : ℕ) :=
  e.shape = a.info.key / 39200 ∧ e.shape < 6 ∧ e.first = a.info.key % 140 ∧
    e.h = 17 ∧ e.l = 17 ∧ Valid e w ∧
    ∀ i : Fin 140, OddCoverPacked.slot (funds a.packed) i.val =
      OddCoverWords.funds (OddCoverWords.readAt i.val w)

theorem source_middle {a : Entry} (h : a ∈ vectorMiddle) :
    Source a (midEntry a.info.key) (midWord a) := by
  obtain ⟨hc,hv,hr⟩ := middle_read h
  exact ⟨rfl,hc,rfl,rfl,rfl,hv,hr⟩

theorem source_main {a : Entry} (h : a ∈ vectorMain) :
    ∃ e w, (e,w) ∈ ordinary.zip rowsOrd ∧ Source a e w := by
  obtain ⟨e,w,hm,hk,hr⟩ := ordinary_read h
  obtain ⟨hc,hj,hf,hh,hl,hv⟩ := zip_valid hm
  unfold tag at hk
  exact ⟨e,w,hm,by omega,hc,by omega,hh,hl,hv,hr⟩

theorem Source.matches {a : Entry} (h : Source a e w)
    (S : Site (frame16 (a.info.key/39200)))
    (hs : (S.row,S.col,S.bl) = decodeV16 (a.info.key%140)) : S.Matches 0 e := by
  obtain ⟨hc,hu,hf,hh,hl,_⟩ := h
  refine ⟨?_,?_,hh,hl⟩
  · have he : e.shape < 6 := hu
    rw [← hc]
    exact (encode16 ⟨e.shape,he⟩).2.symm
  · rw [hs,vcode16 _ (Nat.mod_lt _ (by decide))]
    exact hf

end
end OddCoverVectors
#print axioms OddCoverVectors.word_reserve
#print axioms OddCoverVectors.source_main
