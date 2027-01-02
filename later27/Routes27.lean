import Transfer27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverBridge26
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 50000
set_option Elab.async false

theorem direct_bounds : OddCoverTail26.ordinary.all
    (fun e => decide (e.xi7 < 280 ∧ e.first < 140)) = true := by decide +kernel

attribute [local irreducible] rowsLeaf rowsMain rowsMiddle OddCoverTail26.ordinary
  frame16 OddCoverTail26.index peak rates body Spatial site terminal ten

def Keep (e : Entry) (r : Certificate) (v : ℕ) : Prop :=
  ∀ a b : Row, ∀ k < 28, v = 28*b.val+k → valid e r a b ≠ true

theorem spatial_all {e : Entry} {r : Certificate}
    (hs : ∀ v < 140, Keep e r v → Spatial (560*e.shape) e.xi7 e r v) :
    ∀ v < 140, Spatial (560*e.shape) e.xi7 e r v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    by_cases h : Keep e r v
    · exact hs v hv h
    unfold Keep at h
    push Not at h
    obtain ⟨a,b,k,hk,rfl,hw⟩ := h
    have hab : a.val < b.val := by
      have t := hw
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at t
      exact t.1.1.1.1
    exact move_spatial hw hk (ih _ (by omega) (by omega))

theorem erase (i v : ℕ) {fs : List OddCoverTotals25.Price} {ws : List ℕ}
    (h : covers v fs ws) : covers v (fs.eraseIdx i) (ws.eraseIdx i) := by
  induction i generalizing fs ws with
  | zero =>
    cases fs <;> cases ws <;> simp_all [covers]
  | succ i ih =>
    cases fs with
    | nil => cases ws <;> simp_all [covers]
    | cons f fs =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        rw [covers] at h
        exact ⟨h.1,ih h.2⟩

theorem erase_34 {g j v : ℕ} {e : Entry} {r : Certificate}
    (h : Spatial g j e r v) : Remaining g j (site e v) r v := by
  unfold Spatial at h
  exact ⟨erase 34 v h.1,h.2⟩

def DirectMiddle (r : Certificate) (v : ℕ) :=
  let e := midEntry r.key
  if r.key ∈ ten then Remaining (560*e.shape) e.xi7 (site e v) r v
  else Spatial (560*e.shape) e.xi7 e r v

theorem middle_actual {r : Certificate} (hr : r ∈ rowsMiddle)
    {v : ℕ} (hv : v < 140) (h : DirectMiddle r v) :
    Spatial (560*(midEntry r.key).shape) (midEntry r.key).xi7 (midEntry r.key) r v := by
  unfold DirectMiddle at h
  dsimp only at h
  split at h
  · next hk =>
    have ht := ten_tariff134 hr hk v hv
    unfold Spatial
    exact ⟨put_back _ _ v _ r (paidMiddle _ hr).1 ht h,h.2⟩
  · exact h

theorem middle_need {r : Certificate} {a : OddCoverVectors.Entry} (hk : r.key = a.info.key)
    {v : ℕ} (hs : Spatial (560*(midEntry r.key).shape) (midEntry r.key).xi7 (midEntry r.key) r v) :
    Pairing26.need a r v := by
  rw [hk] at hs
  unfold Pairing26.need
  split
  · exact erase_34 hs
  · exact hs

structure Smaller : Prop where
  mid : ∀ r ∈ rowsMiddle, ∀ v < 140, Keep (midEntry r.key) r v → DirectMiddle r v
  main : ∀ z ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary,
    ∀ r ∈ rowsMain, r.key = z.1.info.key → Good false z.2 r →
      ∀ v < 140, Keep z.2 r v → Spatial (560*z.2.shape) z.2.xi7 z.2 r v
  leaf : ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ v < 140, Keep e r v → Spatial (560*e.shape) e.xi7 e r v
  selected : Gaps

theorem leaf_all (h : Smaller) {e : Entry} (he : e ∈ terminal)
    {r : Certificate} (hr : r ∈ rowsLeaf) (hid : leafGroup r = terminalId e)
    {v : ℕ} (hv : v < 140) : Spatial 1120 e.xi7 e r v := by
  have ht := spatial_all (h.leaf e he r hr hid) v hv
  have hs := (of_decide_eq_true (List.all_eq_true.mp limits e he)).1
  rw [hs] at ht
  exact ht

theorem restore_tests (h : Smaller) : Stage26.LaterTests := by
  constructor
  · intro a _ r hr hk v hv
    exact middle_need hk (spatial_all
      (fun w hw hw' => middle_actual hr hw (h.mid _ hr _ hw hw')) v hv)
  · rintro ⟨a,e⟩ hz r hr hi hg v hv
    obtain ⟨_,he,ha⟩ := Pairing26.ordered Pairing26.keysMain hz
    have hl := of_decide_eq_true (List.all_eq_true.mp direct_bounds e he)
    have hs := spatial_all (h.main (a,e) hz r hr hi hg) v hv
    change Spatial (form false a) (lowMark false a) e r v
    have hx : form false a = 560 * e.shape := by
      change 560*(a.info.key/39200) = 560*e.shape
      rw [ha,driver];simp only [Bool.false_eq_true,if_false];omega
    have hy : lowMark false a = e.xi7 := by
      change a.info.key/140%280 = e.xi7
      rw [ha,driver];simp only [Bool.false_eq_true,if_false];omega
    rw [hx,hy]
    exact hs
  · intro e he r hr hid v hv
    exact leaf_all h he hr hid hv
  · intro e he r hr hid k hk p hp v hv hx
    by_cases hd : charge r p v < high r v
    · exact h.selected e he r hr hid k hk p hp v hv hx hd
    · exact gap_closed (leaf_all h he hr hid hv) k hd

theorem bills (h : Smaller) : Stage26.Bills := Stage26.later (restore_tests h)
end
end Later27
#print axioms Later27.restore_tests
#print axioms Later27.bills
