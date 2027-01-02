import Restore26
import Complete26
import AttachFour26

namespace OddCoverTail26
open OddCoverTotals25 OddCoverLater25 OddCoverPacked
open OddCoverReserve
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
set_option Elab.async false

def ten := keys ++ keysFour

theorem ten_distinct : ten.length = 10 ∧ ten.Nodup := by decide +kernel
theorem ten_live : ten.all (fun x => (rowsMiddle.map (·.key)).contains x) = true :=
  by decide +kernel
theorem middle_tail : rowsMiddle.all (fun r => !(ten.contains r.key) ||
    linked false (midEntry r.key) r) = true := by decide +kernel
theorem shape1 : keys.all (fun j => 560 * (j / 39200) == 560) = true := by decide +kernel
theorem shape4 : keysFour.all (fun j => 560 * (j / 39200) == 2240) = true := by decide +kernel

attribute [local irreducible] rowsMiddle site peak midEntry keys keysFour rates
  Remaining commonPart

theorem selected_tail {r : Certificate} (hr : r ∈ rowsMiddle) (hk : r.key ∈ ten) :
    Good false (midEntry r.key) r := by
  have hj := List.all_eq_true.mp middle_tail r hr
  have hx : ten.contains r.key = true := List.contains_iff_mem.mpr hk
  simp only [hx,Bool.not_true,Bool.false_or] at hj
  exact linked_good hj

theorem selected_tariff (check4 : ∀ p < 140, testBandFour p = true)
    {r : Certificate} (hr : r ∈ rowsMiddle) (hk : r.key ∈ ten) (v : ℕ) (hv : v < 140) :
    peak (560*(r.key/39200)) ((site (midEntry r.key) v).mid 33) ≤
      slot (clean ((r.parts[34]?).getD 0)) v := by
  rcases List.mem_append.mp hk with h|h
  · rw [eq_of_beq (List.all_eq_true.mp shape1 _ h)]
    exact tariff134 hr h v hv
  · rw [eq_of_beq (List.all_eq_true.mp shape4 _ h)]
    exact get_peakFour hr h (check4 v hv)

def Reduced : Prop := ∀ a ∈ OddCoverVectors.vectorMiddle, a.info.key ∈ ten →
    ∃ r ∈ rowsMiddle, r.key = a.info.key ∧ ∀ v < 140,
      Remaining (form false a) (lowMark false a) (site (midEntry r.key) v) r v →
      commonPart (form false a) (lowMark false a) (site (midEntry r.key) v) +
        peak (form false a) (site (midEntry r.key) v).highT ≤
        slot (OddCoverVectors.cost a.packed) v

theorem reduce_ten (check4 : ∀ p < 140, testBandFour p = true) : Reduced := by
  intro a ha hk
  obtain ⟨r,hr,hk',hu⟩ := OddCoverLater25.middle a ha
  rw [← hk'] at hk
  refine ⟨r,hr,hk',?_⟩
  intro v hv h
  have hp := selected_tariff check4 hr hk v hv
  have hf : 560*(r.key/39200) = form false a := by rw [hk'];rfl
  rw [hf] at hp
  exact hu v hv _ (restore (selected_tail hr hk) (paidMiddle r hr).1 hv hp h)

end
end OddCoverTail26
#print axioms OddCoverTail26.reduce_ten
