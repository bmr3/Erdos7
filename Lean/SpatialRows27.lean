import Zipped27

/-! Convert three Boolean checks on actual source rows to the remaining
spatial tests. The ordinary and secondary zips are justified by their key
lists and the corresponding source uniqueness lemmas. -/
namespace Later27
open OddCoverShape OddCoverTotals25 OddCoverBridge26
open OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
set_option Elab.async false

abbrev RowTest := Entry → Certificate → ℕ → Bool

def checkMid (test : RowTest) :=
  rowsMiddle.all fun r => (List.range 140).all (test (midEntry r.key) r)

def checkMain (test : RowTest) :=
  (OddCoverTail26.ordinary.zip rowsMain).all fun z => (List.range 140).all (test z.1 z.2)

def checkLeaf (test : RowTest) :=
  (terminal.zip rowsLeaf).all fun z => (List.range 140).all (test z.1 z.2)

theorem spatial_alignment :
    OddCoverTail26.ordinary.map (driver false) = rowsMain.map (·.key) := by decide +kernel
theorem leaf_mixed : terminal.all (fun e => !(uniform e)) = true := by decide +kernel

attribute [local irreducible] rowsMain rowsMiddle rowsLeaf terminal OddCoverTail26.ordinary
  OddCoverVectors.vectorMain uniform site mainNeed

private theorem partner {es : List Entry} {rs : List Certificate}
    {f : Entry → ℕ} {g : Certificate → ℕ} (h : es.map f = rs.map g)
    {r : Certificate} (hr : r ∈ rs) :
    ∃ e ∈ es, (e,r) ∈ es.zip rs ∧ f e = g r := by
  induction rs generalizing es with
  | nil => contradiction
  | cons s rs ih =>
    cases es with
    | nil => contradiction
    | cons a es =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp hr with rfl|ht
      · exact ⟨a,List.mem_cons_self,List.mem_cons_self,h.1⟩
      obtain ⟨e,he,hz,hk⟩ := ih h.2 ht
      exact ⟨e,List.mem_cons_of_mem _ he,List.mem_cons_of_mem _ hz,hk⟩

theorem main_aligned {e : Entry} (he : e ∈ OddCoverTail26.ordinary)
    {r : Certificate} (hr : r ∈ rowsMain) (hg : Good false e r) :
    (e,r) ∈ OddCoverTail26.ordinary.zip rowsMain := by
  obtain ⟨f,hf,hz,hk⟩ := partner spatial_alignment hr
  have eq := Pairing26.unique Pairing26.orderMain hf he (hk.trans hg.1)
  rwa [eq] at hz

theorem leaf_aligned {e : Entry} (he : e ∈ terminal)
    {r : Certificate} (hr : r ∈ rowsLeaf) (hid : leafGroup r = terminalId e) :
    (e,r) ∈ terminal.zip rowsLeaf := by
  obtain ⟨f,hf,hz,hk⟩ := partner exact_groups.symm hr
  have eq := terminal_unique hf he (hk.trans hid)
  rwa [eq] at hz

private theorem to_short {e : Entry} {r : Certificate} {v : ℕ}
    (hs : Spatial (560*e.shape) e.xi7 e r v) : mainNeed r e v := by
  unfold mainNeed
  split
  · exact erase_34 hs
  · exact hs

/-- A soundness lemma can be restricted to retained vertices. The price
at index 34 can also be omitted when the source has uniform weights. -/
theorem spatialRowsOn (test : RowTest)
    (sound : ∀ e r v, v < 140 → Keep e r v → test e r v = true → mainNeed r e v)
    (hm : checkMid test = true) (ho : checkMain test = true)
    (hl : checkLeaf test = true) : OpenSpatial := by
  constructor
  · intro r hr v hv hk
    have ht := List.all_eq_true.mp (List.all_eq_true.mp hm r hr) v (List.mem_range.mpr hv)
    have hs := sound (midEntry r.key) r v hv hk ht
    unfold mainNeed at hs
    split at hs
    · exact hs
    · exact erase_34 hs
  · rintro ⟨a,e⟩ hz r hr _ hg v hv hk
    obtain ⟨_,he,_⟩ := Pairing26.ordered Pairing26.keysMain hz
    have hp := main_aligned he hr hg
    exact sound e r v hv hk (List.all_eq_true.mp (List.all_eq_true.mp ho (e,r) hp)
      v (List.mem_range.mpr hv))
  · intro e he r hr hid v hv hk
    have hp := leaf_aligned he hr hid
    have hs := sound e r v hv hk (List.all_eq_true.mp (List.all_eq_true.mp hl (e,r) hp)
      v (List.mem_range.mpr hv))
    have hx := List.all_eq_true.mp leaf_mixed e he
    have hn : uniform e ≠ true := by intro hu; simp [hu] at hx
    rw [mainNeed,if_neg hn] at hs
    exact hs

theorem spatialRows (test : RowTest)
    (sound : ∀ e r v, test e r v = true → Spatial (560*e.shape) e.xi7 e r v)
    (hm : checkMid test = true) (ho : checkMain test = true)
    (hl : checkLeaf test = true) : OpenSpatial :=
  spatialRowsOn test (fun e r v _ _ h => to_short (sound e r v h)) hm ho hl

theorem spatialRowsShort (test : RowTest)
    (sound : ∀ e r v, test e r v = true → mainNeed r e v)
    (hm : checkMid test = true) (ho : checkMain test = true)
    (hl : checkLeaf test = true) : OpenSpatial :=
  spatialRowsOn test (fun e r v _ _ => sound e r v) hm ho hl

/-- Skip a row only when an already checked transposition can transport the result. -/
def onKept (test : RowTest) (e : Entry) (r : Certificate) (v : ℕ) :=
  (List.finRange 5).any (fun a => valid e r a (decodeV16 v).1) || test e r v

theorem kept_test {test : RowTest} {e : Entry} {r : Certificate} {v : ℕ} (hv : v < 140)
    (hk : Keep e r v) (ht : onKept test e r v = true) : test e r v = true := by
  simp only [onKept,Bool.or_eq_true] at ht
  apply ht.resolve_left
  intro h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact hk a (decodeV16 v).1 (v%28) (by omega) (by simp only [decodeV16];omega) ha

theorem spatialRowsKept (test : RowTest)
    (sound : ∀ e r v, test e r v = true → Spatial (560*e.shape) e.xi7 e r v)
    (hm : checkMid (onKept test) = true) (ho : checkMain (onKept test) = true)
    (hl : checkLeaf (onKept test) = true) : OpenSpatial :=
  spatialRowsOn (onKept test)
    (fun e r v hv hk h => to_short (sound e r v (kept_test hv hk h))) hm ho hl

theorem spatialRowsShortKept (test : RowTest)
    (sound : ∀ e r v, test e r v = true → mainNeed r e v)
    (hm : checkMid (onKept test) = true) (ho : checkMain (onKept test) = true)
    (hl : checkLeaf (onKept test) = true) : OpenSpatial :=
  spatialRowsOn (onKept test)
    (fun e r v hv hk h => sound e r v (kept_test hv hk h)) hm ho hl

end
end Later27
#print axioms Later27.spatial_alignment
#print axioms Later27.spatialRows
#print axioms Later27.spatialRowsShort
#print axioms Later27.spatialRowsKept
#print axioms Later27.spatialRowsShortKept
