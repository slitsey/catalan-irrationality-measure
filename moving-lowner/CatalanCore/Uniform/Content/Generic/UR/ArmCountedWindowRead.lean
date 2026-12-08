module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryLocalSound
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The actual counted period bounds of a window. -/
def armCountedWindowBounds (i : LownerFormulaIndex) (w : LownerFormulaWindow) : LownerLabelBounds :=
  lownerWindowLabelBounds w 0 1 (i.floors[0]?.getD 0) (i.floors[1]?.getD 0)

/-- The rational digit evaluated on an occupied period of the window. -/
def armCountedWindowDigit (i : LownerFormulaIndex) (w : LownerFormulaWindow) (N : ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (j : ℕ) : LownerDigit :=
  lownerReadDigit sources (fun t => lownerArmDigitCount w t.label j N (i.floors[t.label]?.getD 0))

/-- The exact early bit used by the counted read. -/
def armCountedWindowEarly (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (heads : List ℕ) (j : ℕ) : Bool :=
  decide (j < (lownerWindowKey i heads [] w).earlyStop)

private theorem armCounted_lt_min_fold (xs : List ℕ) (f : ℕ → ℕ) (j b : ℕ) :
    j < xs.foldl (fun a l => min a (f l)) b ↔ j < b ∧ ∀ l ∈ xs, j < f l := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, lt_min_iff, List.forall_mem_cons]
    tauto

/-- An early period has no completed head pole for any of the head labels. -/
theorem armCountedWindow_early_iff (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (heads : List ℕ) (j : ℕ) :
    armCountedWindowEarly i w heads j = true ↔ j < (armCountedWindowBounds i w).upper ∧
      ∀ l ∈ heads, (j : ℤ) - i.floors[l]?.getD 0 + (if w.cutBelow l then 1 else 0) ≤ 0 := by
  simp only [armCountedWindowEarly, decide_eq_true_iff, lownerWindowKey, armCounted_lt_min_fold]
  apply and_congr Iff.rfl
  have h (l : ℕ) :
      j < ((1 : ℤ) - ((if w.cutBelow l then 1 else 0) - i.floors[l]?.getD 0)).toNat ↔
        (j : ℤ) - i.floors[l]?.getD 0 + (if w.cutBelow l then 1 else 0) ≤ 0 := by
    omega
  simp only [h]

/-- The single window read consumed by the candidate forms. -/
def armCountedWindowCount (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (N : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    LownerArmWindowCount :=
  lownerApplyWindowRead (lownerArmPaired sources) w (lownerReadWindowKey N sources (lownerWindowKey i heads sources w))

private theorem armCounted_fold_zip (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (offset : ℕ → ℤ) (N j : ℕ) (acc : LownerDigit) :
    (sources.zip (sources.map fun t => offset t.1.label)).foldl
      (fun acc (src, δ) => acc.add (src.2[min N ((j : ℤ) + δ).toNat]?.getD LownerDigit.zero)) acc =
    sources.foldl (fun acc (src, ts) =>
      acc.add (ts[min N ((j : ℤ) + offset src.label).toNat]?.getD LownerDigit.zero)) acc := by
  induction sources generalizing acc with
  | nil => rfl
  | cons src sources ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    exact ih _

private theorem armCounted_early_congr (xs ys : List ℕ) (digits V : ℕ → LownerDigit)
    (early : ℕ → Bool) (hx : ∀ j ∈ xs, digits j = V j) (hy : ∀ j ∈ ys, digits j = V j) :
    lownerArmEarlyCount digits early xs ys = lownerArmEarlyCount V early xs ys := by
  unfold lownerArmEarlyCount
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  have hAll : (xs.all fun i => lownerBlockEntry digits i j == 0) =
      (xs.all fun i => lownerBlockEntry V i j == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h i hi <;> simpa only [lownerBlockEntry, hx i hi, hy j hj] using h i hi
  rw [hAll]

/-- The stored window read is the ordinary rational frame on the exact
occupied period lists and the counted prefix digits. -/
theorem armCountedWindow_count_eq (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (N : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (hBounds : (armCountedWindowBounds i w).lower ≤ (armCountedWindowBounds i w).upper) :
    let B := armCountedWindowBounds i w
    let digits := armCountedWindowDigit i w N sources
    let early := armCountedWindowEarly i w heads
    let rs := B.labels 0
    let cs := B.labels 1
    let frame : LownerJointFrame ℚ := ⟨cs.map fun j => (1, (digits j).value),
      rs.map fun j => ⟨(1, (digits j).value), cs.map (lownerBlockEntry digits j)⟩⟩
    let moments := lownerJointMoments frame
    armCountedWindowCount i w N heads sources =
      ⟨w.weight, ⟨moments.1, lownerArmEarlyCount digits early rs cs⟩,
        ⟨moments.2, lownerArmEarlyCount digits early cs rs⟩, lownerArmPaired sources⟩ := by
  dsimp only
  let B := armCountedWindowBounds i w
  let key := lownerWindowKey i heads sources w
  let V := armCountedWindowDigit i w N sources
  let early := armCountedWindowEarly i w heads
  let rs := B.labels 0
  let cs := B.labels 1
  let offset (l : ℕ) : ℤ := (if w.cutBelow l then 1 else 0) - (i.floors[l]?.getD 0)
  let ds := ((List.range key.upper).map (fun j =>
    (sources.zip key.offsets).foldl (fun acc (src, δ) =>
      acc.add (src.2[min N ((j : ℤ) + δ).toNat]?.getD LownerDigit.zero)) LownerDigit.zero)).toArray
  let digits (j : ℕ) := ds[j]?.getD LownerDigit.zero
  have hDigit (j : ℕ) (hj : j < B.upper) : digits j = V j := by
    have hj' : j < key.upper := hj
    simp only [digits, ds, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hj', Option.map_some, Option.getD_some]
    change (sources.zip (sources.map fun t => offset t.1.label)).foldl _ _ = _
    rw [armCounted_fold_zip]
    unfold V armCountedWindowDigit lownerReadDigit
    apply congrArg (fun f => sources.foldl f LownerDigit.zero)
    funext acc a
    rcases a with ⟨src, ts⟩
    have he : (j : ℤ) + ((if w.cutBelow src.label then 1 else 0) - i.floors[src.label]?.getD 0) =
        (j : ℤ) - i.floors[src.label]?.getD 0 + (if w.cutBelow src.label then 1 else 0) := by
      ring
    simp only [lownerArmDigitCount, offset, he]
  have hR (j : ℕ) (hj : j ∈ rs) : digits j = V j :=
    hDigit j ((B.mem_labels 0 j hBounds).mp hj).1
  have hC (j : ℕ) (hj : j ∈ cs) : digits j = V j :=
    hDigit j ((B.mem_labels 1 j hBounds).mp hj).1
  have hf : (⟨cs.map fun j => (1, (digits j).value),
      rs.map fun j => ⟨(1, (digits j).value), cs.map (lownerBlockEntry digits j)⟩⟩ : LownerJointFrame ℚ) =
    ⟨cs.map fun j => (1, (V j).value), rs.map fun j => ⟨(1, (V j).value), cs.map (lownerBlockEntry V j)⟩⟩ := by
    congr 1
    · exact List.map_congr_left (fun j hj => by rw [hC j hj])
    · apply List.map_congr_left
      intro j hj
      rw [hR j hj]
      congr 1
      apply List.map_congr_left
      intro k hk
      simp only [lownerBlockEntry, hR j hj, hC k hk]
  have hRead : lownerReadWindowKey N sources key =
      (let frame : LownerJointFrame ℚ := ⟨cs.map fun j => (1, (V j).value),
          rs.map fun j => ⟨(1, (V j).value), cs.map (lownerBlockEntry V j)⟩⟩
        let moments := lownerJointMoments frame
        (⟨moments.1, lownerArmEarlyCount V early rs cs⟩,
          ⟨moments.2, lownerArmEarlyCount V early cs rs⟩)) := by
    unfold lownerReadWindowKey
    change (match lownerJointMoments (⟨cs.map fun j => (1, (digits j).value),
        rs.map fun j => ⟨(1, (digits j).value), cs.map (lownerBlockEntry digits j)⟩⟩ : LownerJointFrame ℚ) with
      | (cm, rm) => ((⟨cm, lownerArmEarlyCount digits early rs cs⟩ : LownerArmSide),
        (⟨rm, lownerArmEarlyCount digits early cs rs⟩ : LownerArmSide))) = _
    rw [hf, armCounted_early_congr rs cs digits V early hR hC,
      armCounted_early_congr cs rs digits V early hC hR]
  exact congrArg (lownerApplyWindowRead (lownerArmPaired sources) w) hRead

#print axioms armCountedWindow_count_eq
#print axioms armCountedWindow_early_iff

end CatalanCore.Uniform.Content.Generic.UR
