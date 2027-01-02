import RowTerms27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] frame16 OddCoverTail26.index site peak rates body

theorem move_weigh {e : Entry} {a b : Row} (hb : baseOK e.shape a b = true)
    (hf : fixed e a b = true) (hw : sameWeights e a b = true) {k : ℕ} (hk : k < 28)
    {P : Grid → ℕ → ℕ} (hp : ∀ z : Grid, ∀ n, P (Equiv.swap a b z.1,z.2) n = P z n) :
    (swapAction hb).Relates (weigh e (28*a.val+k) P) (weigh e (28*b.val+k) P) := by
  intro u _ v _ z _ n
  change factor e (28*b.val+k) u v (Equiv.swap a b z.1,z.2) * P (Equiv.swap a b z.1,z.2) n =
    factor e (28*a.val+k) u v z * P z n
  rw [swap_factor hb hf hw hk,hp]

theorem move_low {e : Entry} {a b : Row} (hb : baseOK e.shape a b = true)
    (hf : fixed e a b = true) (hw : sameWeights e a b = true) {k : ℕ} (hk : k < 28) :
    rates (560*e.shape) (site e (28*a.val+k)).low e.xi7 =
      rates (560*e.shape) (site e (28*b.val+k)).low e.xi7 := by
  have h := move_weigh hb hf hw hk (P := first false e) (fun z n => first_fixed hw z false n)
  have he : (swapAction hb).mark (decodeQ16 e.xi7) = decodeQ16 e.xi7 := by
    simp only [fixed,Bool.and_eq_true] at hf
    have ht := hf.1.2
    exact Prod.ext rfl (Prod.ext (swap_fixes ht) rfl)
  have hx := (swapAction hb).transport_best h (decodeQ16 e.xi7)
  rw [he] at hx
  simp only [site,rates]
  exact hx

theorem move_mid {e : Entry} {a b : Row} (hb : baseOK e.shape a b = true)
    (hf : fixed e a b = true) (hw : sameWeights e a b = true) {k : ℕ} (hk : k < 28)
    (i : Fin 39) :
    peak (560*e.shape) ((site e (28*a.val+k)).mid i) =
      peak (560*e.shape) ((site e (28*b.val+k)).mid i) := by
  simp only [peak,site]
  exact (swapAction hb).transport_bestPeak
    (move_weigh hb hf hw hk (P := continuation (tag i) e)
      (fun z n => rest_fixed hb hf hw z (tag i) n))

theorem move_high {e : Entry} {a b : Row} (hb : baseOK e.shape a b = true)
    (hf : fixed e a b = true) (hw : sameWeights e a b = true) {k : ℕ} (hk : k < 28) :
    peak (560*e.shape) (site e (28*a.val+k)).highT =
      peak (560*e.shape) (site e (28*b.val+k)).highT := by
  simp only [peak,site]
  exact (swapAction hb).transport_bestPeak
    (move_weigh hb hf hw hk (P := first true e) (fun z n => first_fixed hw z true n))

theorem move_body {e : Entry} {a b : Row} (hb : baseOK e.shape a b = true)
    (hf : fixed e a b = true) (hw : sameWeights e a b = true) {k : ℕ} (hk : k < 28) :
    (body (560*e.shape) e.xi7 (site e (28*a.val+k))).map worst =
      (body (560*e.shape) e.xi7 (site e (28*b.val+k))).map worst := by
  simp only [body,List.map_cons,List.map_map,Function.comp_def,worst_const,worst_rates,
    move_low hb hf hw hk,move_mid hb hf hw hk]

theorem move_covers {v w : ℕ} {fs gs : List OddCoverTotals25.Price} {ws : List ℕ}
    (h : covers v fs ws) (he : fs.map worst = gs.map worst)
    (hw : ∀ t ∈ ws, slot (clean t) v = slot (clean t) w) : covers w gs ws := by
  induction fs generalizing gs ws with
  | nil =>
    cases gs <;> cases ws <;> simp_all [covers]
  | cons f fs ih =>
    cases ws with
    | nil => contradiction
    | cons t ws =>
      cases gs with
      | nil => contradiction
      | cons g gs =>
        simp only [List.map_cons,List.cons.injEq] at he
        rw [covers] at h
        refine ⟨(worst_le _ _).mp ?_,ih h.2 he.2 (fun y hy => hw y (List.mem_cons_of_mem _ hy))⟩
        rw [← he.1,← hw t List.mem_cons_self]
        exact (worst_le _ _).mpr h.1

theorem move_spatial {e : Entry} {r : Certificate} {a b : Row}
    (h : valid e r a b = true) {k : ℕ} (hk : k < 28)
    (hp : Spatial (560*e.shape) e.xi7 e r (28*a.val+k)) :
    Spatial (560*e.shape) e.xi7 e r (28*b.val+k) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,hb⟩,hf⟩,hw⟩,hs⟩ := h
  have hs' := List.all_eq_true.mp hs
  refine ⟨move_covers hp.1 (move_body hb hf hw hk) ?_,?_⟩
  · intro w ha
    exact row_slot (eq_of_beq (hs' w (List.mem_cons_of_mem _ (List.mem_of_mem_take ha)))) _ hk
  · have hi := row_slot (eq_of_beq (hs' _ List.mem_cons_self)) _ hk
    unfold high
    rw [← move_high hb hf hw hk,← hi]
    exact hp.2

end
end Later27
#print axioms Later27.move_spatial
