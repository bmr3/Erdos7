import Common20
import Compare20

/-! Count a common-mark job by its profile, address, representative
vertex and mark. Every such comparison required by the selected arm
occurs in jobs. The bound allows duplicate or unused selection codes. -/
namespace OddCoverBits20
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverSlots OddCoverPacked
  OddCoverRows18 OddCoverRows19
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] maps18 selected20

def width (z : ℕ × ℕ) :=
  (List.finRange 5).all fun x => (kept z.2 x).length == sizeAt z.1 x

private theorem widths : (plain19.all width && maps18.all width) = true := by decide +kernel

theorem charge_eq {r : Profile15} {g w : ℕ} (h : (g,w) ∈ plans19 r) (p : Places) :
    (trimmed w p (retain20 g p)).card = charge (r,g,p) := by
  have ha : (plans19 r).all width = true ∧
      ((plans19 r).all fun z => valid z.1) = true := by
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp widths
    unfold plans19
    split
    · exact ⟨h₁,plain_valid⟩
    · exact ⟨h₂,mapped_valid⟩
  have hv : valid g = true := List.all_eq_true.mp ha.2 _ h
  have hw : (kept w p.1).length = sizeAt g p.1 :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ha.1 _ h) _ (List.mem_finRange _))
  have hk : (kept w p.1).Nodup := (List.nodup_finRange 5).filter _
  simp only [trimmed,card_product,card_univ,Fintype.card_fin,number,
    List.toFinset_card_of_nodup hk,hw,length20,hv,if_true,charge,sideOf,Nat.mul_assoc]

def marksAt (z : Triple) : Finset Quad :=
  if h : ∃ w, (z.2.1,w) ∈ plans19 z.1 then
    trimmed h.choose z.2.2 (retain20 z.2.1 z.2.2) else ∅

def jobs := selected20.sigma marksAt

theorem job_mem {r : Profile15} {g w : ℕ} {p : Places} {q : Quad}
    (hs : (r,g,p) ∈ selected20) (hw : (g,w) ∈ plans19 r)
    (hq : q ∈ trimmed w p (retain20 g p)) : ⟨(r,g,p),q⟩ ∈ jobs := by
  refine mem_sigma.mpr ⟨hs,?_⟩
  have h : ∃ j, (g,j) ∈ plans19 r := ⟨w,hw⟩
  have he : (g,h.choose) = (g,w) :=
    List.inj_on_of_nodup_map (plan_nodup19 r) h.choose_spec hw rfl
  simp only [marksAt,dif_pos h,show h.choose = w from congrArg Prod.snd he]
  exact hq

theorem jobs_bound : jobs.card ≤ 200262 := by
  rw [jobs,card_sigma]
  refine le_trans (sum_le_sum fun z _ => ?_) charge_bound
  unfold marksAt
  split
  · next h => exact (charge_eq h.choose_spec _).le
  · simp

end
end OddCoverBits20
#print axioms OddCoverBits20.charge_eq
#print axioms OddCoverBits20.job_mem
#print axioms OddCoverBits20.jobs_bound
