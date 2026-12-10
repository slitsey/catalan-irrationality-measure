module

public import CatalanCore.GNV.Witness.LRowsFinal
public import CatalanCore.GNV.Witness.RowsFinal

/-!
# Seed rows against the shared rows, one row at a time (hL and hB discharges)

A seed's raw row `s` (a digit list) agrees with the pencil row `a + σ b` of the shared words when
`rowOk σ s a b` holds.  A check is one row per list step; the 232 rows are cut in ten blocks, one
declaration each, so that the kernel cache is freed between blocks.
-/

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CatalanCore.GNV.Witness

open CatalanMeasure.Parametric

/-- `s ≡ a + σ b` digitwise mod `1429`. -/
def rowOk (σc : ℕ) (s a b : List ℕ) : Bool :=
  decide (s.map (· % 1429) = List.zipWith (fun x y => (x + σc * y) % 1429) a b)

theorem rowOk_get {σc : ℕ} {s a b : List ℕ} (h : rowOk σc s a b = true) (c : ℕ)
    (ha : c < a.length) (hb : c < b.length) :
    s.getD c 0 % 1429 = (a.getD c 0 + σc * b.getD c 0) % 1429 := by
  have h' : s.map (· % 1429) = List.zipWith (fun x y => (x + σc * y) % 1429) a b :=
    of_decide_eq_true h
  have e := congrArg (fun l => l[c]?) h'
  simp only [List.getElem?_map, List.getElem?_zipWith, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb] at e
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  cases hs : s[c]? with
  | none => rw [hs] at e; simp at e
  | some x => rw [hs] at e; simpa using e

/-- Row `r` of the seed against rows `r`, `r + 1` of the shared displacement words. -/
def rowL (σc : ℕ) (src : ℕ → List ℕ) (r : ℕ) : Bool :=
  rowOk σc (src r) (decode wR 232 (Lwords.getD r 0)) (decode wR 232 (Lwords.getD (r + 1) 0))

/-- Row `r` of the seed against rows `r`, `r + 1` of the shared base words. -/
def rowB (σc : ℕ) (src : ℕ → List ℕ) (r : ℕ) : Bool :=
  rowOk σc (src r) (decode wR 232 (Blist.getD r 0)) (decode wR 232 (Blist.getD (r + 1) 0))

theorem rows_of_blocks {f : ℕ → Bool}
    (h0 : ∀ i ∈ List.range' 0 24, f i = true) (h1 : ∀ i ∈ List.range' 24 24, f i = true)
    (h2 : ∀ i ∈ List.range' 48 24, f i = true) (h3 : ∀ i ∈ List.range' 72 24, f i = true)
    (h4 : ∀ i ∈ List.range' 96 24, f i = true) (h5 : ∀ i ∈ List.range' 120 24, f i = true)
    (h6 : ∀ i ∈ List.range' 144 24, f i = true) (h7 : ∀ i ∈ List.range' 168 24, f i = true)
    (h8 : ∀ i ∈ List.range' 192 24, f i = true) (h9 : ∀ i ∈ List.range' 216 16, f i = true) :
    ∀ r < 232, f r = true := by
  intro r hr
  have hc : r < 24 ∨ (24 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 96) ∨
      (96 ≤ r ∧ r < 120) ∨ (120 ≤ r ∧ r < 144) ∨ (144 ≤ r ∧ r < 168) ∨ (168 ≤ r ∧ r < 192) ∨
      (192 ≤ r ∧ r < 216) ∨ (216 ≤ r ∧ r < 232) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact h0 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h1 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h2 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h3 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h4 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h5 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h6 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h7 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h8 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact h9 r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem hL_of_rows (σc : ℕ) (src : ℕ → List ℕ) (hrows : ∀ r < 232, rowL σc src r = true)
    (r c : Fin g239.n0) :
    (((src r.val).getD c.val 0 : ℕ) : ZMod 1429) =
      lres g239 1429 r.val c + (σc : ZMod 1429) * lres g239 1429 (r.val + 1) c := by
  have hr : r.val < 232 := r.isLt
  have hc : c.val < 232 := c.isLt
  have h := rowOk_get (hrows r.val hr) c.val (by rw [decode_length]; exact hc)
    (by rw [decode_length]; exact hc)
  rw [decode_getD _ _ _ _ hc, decode_getD _ _ _ _ hc] at h
  rw [lres_stage r.val (by omega) c, lres_stage (r.val + 1) (by omega) c]
  have h5 := (ZMod.natCast_eq_natCast_iff' _ _ 1429).mpr h
  push_cast at h5
  simp only [stageL]
  exact h5

theorem hB_of_rows (σc : ℕ) (src : ℕ → List ℕ) (hrows : ∀ r < 232, rowB σc src r = true)
    (r c : Fin g239.n0) :
    (((src r.val).getD c.val 0 : ℕ) : ZMod 1429) =
      bres g239 1429 r.val c + (σc : ZMod 1429) * bres g239 1429 (r.val + 1) c := by
  have hr : r.val < 232 := r.isLt
  have hc : c.val < 232 := c.isLt
  have h := rowOk_get (hrows r.val hr) c.val (by rw [decode_length]; exact hc)
    (by rw [decode_length]; exact hc)
  rw [decode_getD _ _ _ _ hc, decode_getD _ _ _ _ hc] at h
  rw [bres_stage r.val (by omega) c, bres_stage (r.val + 1) (by omega) c]
  have h5 := (ZMod.natCast_eq_natCast_iff' _ _ 1429).mpr h
  push_cast at h5
  simp only [stageB]
  exact h5

end CatalanCore.GNV.Witness
