import Unique14
import Assign13
import Audit12
/-! Selection for the finite list of 1903 conditioned keys. Membership of a
key for the outstanding initial cases is a separate obligation. -/

namespace OddCoverReserve
open OddCoverWords OddCoverTerminal OddCoverAudit
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def key (e : Entry) := (e.shape,e.xi7,e.first)
def hardKeys := (2,11,47) :: (2,151,47) :: (2,207,47) :: ordinary.map key

theorem hard_count : hardKeys.length = 1903 := by
  simp only [hardKeys,List.length_cons,List.length_map,ordinary_size]

attribute [local irreducible] ordinary rowsOrd

theorem hard_unique : hardKeys.Nodup := by
  have hs (j : Nat) (hj : j = 11 ∨ j = 151 ∨ j = 207) : (2,j,47) ∉ ordinary.map key := by
    intro hm
    obtain ⟨e,he,h⟩ := List.mem_map.mp hm
    have hn := ordinary_nonspecial e he
    simp only [key,Prod.mk.injEq] at h
    rcases hj with rfl|rfl|rfl <;> simp [exceptional,h.1,h.2.1,h.2.2] at hn
  have hn : (ordinary.map key).Nodup := by
    apply List.pairwise_map.mpr
    refine ordinary_unique.imp ?_
    intro e f h he
    simp only [key,Prod.mk.injEq] at he
    simp [tag,he.1,he.2.1,he.2.2] at h
  simp [hardKeys,hn,hs 11 (by decide),hs 151 (by decide),hs 207 (by decide)]

def marks (c j v h l i : Nat) : Leaf :=
  if c = 2 ∧ v = 47 then
    if j = 207 then observed h l i
    else if j = 11 then ⟨17,17,prTag false i⟩
    else if j = 151 then ⟨17,17,prTag true i⟩
    else ⟨17,17,280⟩
  else ⟨17,17,280⟩

def observedMarks (c j v h l i : Nat) : Nat × Nat × Nat :=
  let a := marks c j v h l i
  (a.h,a.l,if c = 2 ∧ v = 47 ∧ j = 207 then a.extra else a.i)

theorem hard_select {c j v : Nat} (hk : (c,j,v) ∈ hardKeys)
    (h l : Fin 16) (i : Fin 280) :
    ∃ e z, key e = (c,j,v) ∧
      (e.h,e.l,e.extra) = observedMarks c j v h.val l.val i.val ∧
      z ∈ rows ∧ Valid e z ∧ ∀ w : Fin 140,
        120000 * bill (readAt w.val z) < 1000000000 * funds (readAt w.val z) := by
  simp only [hardKeys,List.mem_cons,Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|hk
  · obtain ⟨e,z,_,_,hm,hc,hj,hv,hh,hl,hx,hr⟩ := projection false i
    refine ⟨e,z,?_,?_,?_,hr⟩
    · exact Prod.ext hc (Prod.ext hj hv)
    · simp only [hh,hl,hx]; rfl
    · simp only [rows,List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hm))))))
  · obtain ⟨e,z,_,_,hm,hc,hj,hv,hh,hl,hx,hr⟩ := projection true i
    refine ⟨e,z,?_,?_,?_,hr⟩
    · exact Prod.ext hc (Prod.ext hj hv)
    · simp only [hh,hl,hx]; rfl
    · simp only [rows,List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hm))))))
  · obtain ⟨e,z,_,_,hm,hc,hj,hv,hh,hl,hx,hr⟩ := assignment h l i
    refine ⟨e,z,?_,?_,?_,hr⟩
    · exact Prod.ext hc (Prod.ext hj hv)
    · simp only [hh,hl,hx]; rfl
    · simp only [rows,List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inr hm)))))
  · obtain ⟨e,he,heq⟩ := List.mem_map.mp hk
    obtain ⟨idx,hi⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨z,_,hm,hh,hl,hx,hc,_,_,hw,hp⟩ := batch_sound ordinary_ok _ _ hi
    have hz : z ∈ rows := by
      simp only [rowsOrd,List.mem_append] at hm
      simp only [rows,List.mem_append]
      rcases hm with (((ha|ha)|ha)|ha)|ha
      · exact .inl (.inl (.inl (.inl (.inr ha))))
      · exact .inl (.inl (.inl (.inr ha)))
      · exact .inl (.inl (.inr ha))
      · exact .inl (.inr ha)
      · exact .inr ha
    refine ⟨e,z,heq,?_,hz,unpack hc hh hl hw hp,strict hz⟩
    have hf := ordinary_nonspecial e he
    simp only [key,Prod.mk.injEq] at heq
    simp [exceptional,heq.1,heq.2.1,heq.2.2] at hf
    simp only [hh,hl,hx,observedMarks,marks]
    split_ifs <;> first | rfl | simp_all
end OddCoverReserve
#print axioms OddCoverReserve.hard_unique
#print axioms OddCoverReserve.hard_select
