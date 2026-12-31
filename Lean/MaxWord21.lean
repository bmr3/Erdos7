import Round21
import Price21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
attribute [local irreducible] price tag

lemma max_slots {α : Type} [DecidableEq α] (k : ℕ) (hk : 0 < k) (hk' : k ≤ Half)
    (l : List α) (f : α → ℕ) (h : ∀ a, Bounded (f a) k) :
    Bounded (maximum l f) k ∧ ∀ i < size,
      slot (maximum l f) i = l.toFinset.sup (fun a => slot (f a) i) := by
  induction l with
  | nil => simp [maximum,Bounded,zero_slot,hk]
  | cons a l ih =>
    have he (i : ℕ) (hi : i < size) : slot (maximum (a::l) f) i =
        max (slot (f a) i) (slot (maximum l f) i) :=
      slot_laneMax (fun j hj => (h a j hj).trans_le hk') (fun j hj => (ih.1 j hj).trans_le hk') hi
    constructor
    · intro i hi
      rw [he i hi]
      exact max_lt (h a i hi) (ih.1 i hi)
    · intro i hi
      rw [he i hi,ih.2 i hi,List.toFinset_cons,Finset.sup_insert]

lemma sum_slots {α : Type} (l : List α) (hl : l.length ≤ 20) (f : α → ℕ)
    (h : ∀ a, Bounded (f a) M) :
    ∀ i < size, slot (l.map f).sum i ≤ l.length*M ∧
      slot (l.map f).sum i = (l.map (fun a => slot (f a) i)).sum := by
  induction l with
  | nil => simp [zero_slot]
  | cons a l ih =>
    rw [List.length_cons] at hl
    specialize ih (by omega)
    intro i hi
    have hu (t : ℕ) (ht : t < size) :
        slot (f a) t + slot (l.map f).sum t ≤ (l.length+1)*M := by
      have hg := h a t ht
      have hj := (ih t ht).1
      unfold M at *
      omega
    rw [List.map_cons,List.sum_cons,slot_add,List.map_cons,List.sum_cons,List.length_cons]
    · exact ⟨hu i hi,by rw [(ih i hi).2]⟩
    intro t ht
    refine (hu t (ht.trans_lt hi)).trans_lt ?_
    unfold M B
    omega

lemma grid_ok : grid.Nodup ∧ grid.toFinset = (univ : Finset Grid) ∧ grid.length = 20 := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  ext z
  simp [grid]

def FitsOffers : Prop := ∀ t ≤ 48, Bounded (offer t).1 M ∧ Bounded (offer t).2 M

lemma pattern_le (g : ℕ) (b : Fin 2) (s : Places) (z : Grid) : pattern g b s z ≤ 48 := by
  unfold pattern idx
  split_ifs <;> decide

def field (g : ℕ) (b : Fin 2) (s : Places) (z : Grid) := offer (pattern g b s z)

lemma score_slots (H : FitsOffers) (g : ℕ) (b : Fin 2) (s : Places) (i : ℕ) (hi : i < size) :
    slot (score g b s) i < 21*M ∧
    slot (score g b s) i = (∑ z, slot (field g b s z).1 i) +
      univ.sup (fun z => slot (field g b s z).2 i) := by
  have hsum := sum_slots grid grid_ok.2.2.le (fun z => (field g b s z).1)
    (fun z => (H _ (pattern_le g b s z)).1)
  have hmax := max_slots M (by decide) (by decide) grid (fun z => (field g b s z).2)
    (fun z => (H _ (pattern_le g b s z)).2)
  have hu (t : ℕ) (ht : t < size) :
      slot (grid.map fun z => (field g b s z).1).sum t +
      slot (maximum grid fun z => (field g b s z).2) t < 21*M := by
    have hm := hmax.1 t ht
    have ha := (hsum t ht).1
    rw [grid_ok.2.2] at ha
    exact (Nat.add_lt_add_of_le_of_lt ha hm).trans_le (by decide : 20*M + M ≤ 21*M)
  have ha := slot_add (x:=(grid.map fun z => (field g b s z).1).sum)
    (y:=maximum grid fun z => (field g b s z).2)
    (i:=i) (fun j hj => (hu j (hj.trans_lt hi)).trans (by decide))
  constructor
  · exact ha.trans_lt (hu i hi)
  · refine ha.trans ?_
    rw [(hsum i hi).2,hmax.2 i hi,← List.sum_toFinset _ grid_ok.1,grid_ok.2.1]

theorem optimum_slots (H : FitsOffers) (g w : ℕ) (b : Fin 2) :
    Bounded (optimum g w b) (21*M) ∧ ∀ i < size, slot (optimum g w b) i =
      (marks g w).toFinset.sup (fun s => slot (score g b s) i) :=
  max_slots (21*M) (by decide) (by decide) (marks g w) (score g b)
    (fun s i hi => (score_slots H g b s i hi).1)

end
end OddCoverBatch21
