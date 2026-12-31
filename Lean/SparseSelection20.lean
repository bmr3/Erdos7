import Selection20
import Basis15
import Domain16

/-! Entries on which the price of dropping common marks would be too high.
The list can be replaced by any other list when proposing new cost tables.
No correctness of the encoder is assumed. -/
namespace OddCoverPacked
open Finset OddCoverShape OddCoverSlots OddCoverMixed OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def profile20 (n : ℕ) : Profile15 :=
  let a : Fin 7 := ⟨n%8%7,by omega⟩
  let b : Fin 7 := ⟨n/8%7,by omega⟩
  if h : n < 64 ∧ a ≤ b ∧ 0 < b then
    .inl ⟨lightVec (a,b),mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h.2⟩,rfl⟩⟩
  else .inr (decide (106 ≤ n),⟨(n-100)%6,by omega⟩)

def read20 : ℕ → ℕ → List (Profile15 × ℕ × Places)
  | 0,_ => []
  | m+1,x =>
    let t := x%67108864
    (profile20 (t%128),t/128/140,decodeV16 (t/128%140)) :: read20 m (x/67108864)

def selected20 := (choices20.flatMap (fun c => read20 c.1 c.2)).toFinset

lemma read20_length (m x : ℕ) : (read20 m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [read20,List.length_cons,ih]

lemma stream_length20 (L : List (ℕ × ℕ)) :
    (L.flatMap (fun c => read20 c.1 c.2)).length = (L.map Prod.fst).sum := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [List.flatMap_cons,List.length_append,read20_length,ih,
      List.map_cons,List.sum_cons]

theorem selected20_card : selected20.card ≤ 2808 := by
  unfold selected20
  refine (List.toFinset_card_le _).trans ?_
  rw [stream_length20]
  decide +kernel

end
end OddCoverPacked
#print axioms OddCoverPacked.selected20_card
