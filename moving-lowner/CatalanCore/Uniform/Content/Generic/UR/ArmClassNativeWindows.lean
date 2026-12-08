module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassCutIndex
public import CatalanCore.Uniform.Content.Generic.UR.ArmCutWindowsRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmFoldedNativeRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmResidueError
public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

/-- The exact physical cut positions at one interior prime-to-rank point. -/
def armClassPhysicalCuts (i : LownerFormulaIndex) (x : ℚ) : Finset ℚ :=
  ((i.groups.bottom :: (i.groups.interior ++ [i.groups.top])).map (fun g => g.form.eval x)).toFinset

/-- Retained residues in an actual counted window of the chosen parity. -/
noncomputable def armClassGoodResidues (i : LownerFormulaIndex) (n p : ℕ) (deleted : List ℕ)
    (w : LownerFormulaWindow) (b : ℕ) : Finset (Fin p) :=
  let x := (p : ℚ) / n
  let bad := armResidueBad (armClassPhysicalCuts i x) n p 2 deleted
  armGoodResidues n p bad (w.lower.form.eval x : ℝ) (w.upper.form.eval x : ℝ) b

private theorem armClass_rank_mul (n p : ℕ) (hn : 0 < n) (f : ℚ) :
    (n : ℚ) * (f * ((p : ℚ) / n)) = p * f := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  <;> ring

private theorem armClass_good_data {i : LownerFormulaIndex} {n p : ℕ} {deleted : List ℕ}
    {w : LownerFormulaWindow} {b : ℕ} {σ : Fin p}
    (h : σ ∈ armClassGoodResidues i n p deleted w b) :
    let x := (p : ℚ) / n
    (σ.val : ℤ) ∉ armResidueBad (armClassPhysicalCuts i x) n p 2 deleted ∧
      σ.val % 2 = b ∧
      (n : ℝ) * (w.lower.form.eval x : ℝ) < (σ.val : ℝ) ∧
      (σ.val : ℝ) < (n : ℝ) * (w.upper.form.eval x : ℝ) := by
  rw [armClassGoodResidues, armGoodResidues, Finset.mem_filter] at h
  exact h.2

/-- The two bounded strips at the ends of the residue period are always
excluded, as are residues containing paired deletions. -/
theorem armClass_good_endpoints {a : LownerArmClass} {i : LownerFormulaIndex} {n p : ℕ}
    {deleted : List ℕ} {w : LownerFormulaWindow} {b : ℕ} {σ : Fin p}
    (hn : 0 < n) (hr : ArmClassCutRead a ((p : ℚ) / n) i)
    (h : σ ∈ armClassGoodResidues i n p deleted w b) :
    (2 : ℚ) < σ.val ∧ (2 : ℚ) < (p : ℚ) - σ.val ∧
      ∀ j : ℕ, σ.val + p * j ∉ deleted := by
  let x := (p : ℚ) / n
  let cuts := armClassPhysicalCuts i x
  have h₁ : i.groups.bottom.form.eval x = 0 := by
    simp [hr.bottom, lownerBottomForm, Form.eval]
  have h₂ : i.groups.top.form.eval x = x := by
    simp [hr.top, lownerTopForm, Form.eval]
  have hb : (0 : ℚ) ∈ cuts := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i.groups.bottom, List.mem_cons_self, h₁⟩)
  have ht : x ∈ cuts := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i.groups.top,
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), h₂⟩)
  have hgBad := (armClass_good_data h).1
  have hBot : (2 : ℚ) < |(σ.val : ℚ) - (n : ℚ) * 0| := by
    exact_mod_cast armResidueBad_margin hgBad hb
  have hTop : (2 : ℚ) < |(σ.val : ℚ) - (n : ℚ) * x| := by
    exact_mod_cast armResidueBad_margin hgBad ht
  have he : (n : ℚ) * x = p := by
    simpa only [one_mul, mul_one] using armClass_rank_mul n p hn 1
  rw [he, abs_of_neg (sub_neg.mpr (by exact_mod_cast σ.isLt)), neg_sub] at hTop
  exact ⟨by simpa using hBot, hTop, fun _ => armResidueBad_not_deleted σ.isLt hgBad⟩

/-- Both the compiled floor and cut-order bit read the named source at a
retained residue, which is separated by two spacings from that folded cut. -/
theorem armClass_good_source_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {i : LownerFormulaIndex} {n p u : ℕ} {deleted : List ℕ}
    {w : LownerFormulaWindow} {b : ℕ} {σ : Fin p}
    (hn : 0 < n) (hp : 0 < p)
    (hr : ArmClassCutRead (lownerArmClass D M u) ((p : ℚ) / n) i)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b)
    (s : LownerCutSource) (hs : s ∈ (lownerArmClass D M u).cuts) :
    let q := s.slope + s.intercept / ((p : ℚ) / n)
    i.floors[s.label]?.getD 0 = ⌊q⌋ ∧
      (w.cutBelow s.label = true ↔ q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p) ∧
      (2 : ℚ) < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))| := by
  dsimp only
  let x := (p : ℚ) / n
  let y := (σ.val : ℚ) / n
  let q := s.slope + s.intercept / x
  let f := s.cut ⌊q⌋
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : 0 < x := div_pos hpQ hnQ
  obtain ⟨hBad, _, hBelow, hAbove⟩ := armClass_good_data hg
  have hL : w.lower.form.eval x < y :=
    (lt_div_iff₀ hnQ).mpr (by simpa only [mul_comm (n : ℚ)] using
      (show (n : ℚ) * w.lower.form.eval x < σ.val by exact_mod_cast hBelow))
  have hU : y < w.upper.form.eval x :=
    (div_lt_iff₀ hnQ).mpr (by simpa only [mul_comm (n : ℚ)] using
      (show (σ.val : ℚ) < (n : ℚ) * w.upper.form.eval x by exact_mod_cast hAbove))
  have hVal : f.eval x = (q - (⌊q⌋ : ℤ)) * x := armCut_eval_fraction s x hx
  have hScale : (n : ℚ) * f.eval x = p * (q - (⌊q⌋ : ℤ)) := by
    rw [hVal]
    exact armClass_rank_mul n p hn _
  have hNorm : f.eval x < y ↔ q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p := by
    change f.eval x < (σ.val : ℚ) / n ↔ _
    rw [lt_div_iff₀ hnQ, mul_comm (f.eval x), hScale, lt_div_iff₀ hpQ, mul_comm (p : ℚ)]
  have hSome := (hr.labels s hs f).mpr rfl
  have hBit : w.cutBelow s.label = true ↔ f.eval x < y := by
    rw [armCutWindow_cutBelow _ x y w hr.ordered hw hL hU s.label]
    constructor
    · rintro ⟨g, hg, hL, hv⟩
      have he := (hr.labels s hs g.form).mp ⟨g, hg, rfl, hL⟩
      simpa only [he] using hv
    · intro hf
      obtain ⟨g, hg, he, hL⟩ := hSome
      exact ⟨g, hg, hL, by rwa [he]⟩
  have hCut : f.eval x ∈ armClassPhysicalCuts i x := by
    obtain ⟨g, hg, he, _⟩ := hSome
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, by rw [he]⟩)
  have hMargin : (2 : ℚ) < |(σ.val : ℚ) - (n : ℚ) * f.eval x| := by
    exact_mod_cast armResidueBad_margin hBad hCut
  refine ⟨?_, hBit.trans hNorm, by simpa only [hScale] using hMargin⟩
  rw [hr.floors, armClass_cutFloor D M u s hs]
  rfl

/-- The actual alternating frame sides have exactly the counted label
bounds at each retained residue of the window. -/
theorem armClass_native_window_labels (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {i : LownerFormulaIndex} {n p u : ℕ} {deleted : List ℕ}
    {w : LownerFormulaWindow} {b : ℕ} {σ : Fin p}
    (hn : 0 < n) (hp : 0 < p) (hpOdd : p % 2 = 1) (hM : M.Covers D.shifts)
    (hr : ArmClassCutRead (lownerArmClass D M u) ((p : ℚ) / n) i)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b) :
    let B := lownerWindowLabelBounds w 0 1 (i.floors[0]?.getD 0) (i.floors[1]?.getD 0)
    ∀ d < 2, ∀ j : ℕ,
      ((σ.val + p * j : ℕ) : ℤ) ∈
        (if d = 0 then rowSet n (armModeSuffixAt M n) deleted else colSet n (armModeSuffixAt M n) deleted) ↔
        j ∈ B.labels ((σ.val + n + d) % 2) := by
  dsimp only
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  let B := lownerWindowLabelBounds w 0 1 (i.floors[0]?.getD 0) (i.floors[1]?.getD 0)
  obtain ⟨hLeft, hRight, hDeleted⟩ := armClass_good_endpoints hn hr hg
  have hCore := armClass_good_source_cut D M hn hp hr hw hg ⟨0, 0, 1⟩
    (by simp [LownerArmClass.cuts])
  have hSuffix := armClass_good_source_cut D M hn hp hr hw hg ⟨1, 0, a.upper⟩
    (by simp [a, LownerArmClass.cuts])
  let q₀ := (1 : ℚ) / x
  let q₁ := a.upper / x
  have h₀ : i.floors[0]?.getD 0 = ⌊q₀⌋ ∧
      (w.cutBelow 0 = true ↔ q₀ - (⌊q₀⌋ : ℤ) < (σ.val : ℚ) / p) ∧
      (2 : ℚ) < |(σ.val : ℚ) - p * (q₀ - (⌊q₀⌋ : ℤ))| := by
    simpa only [q₀, zero_add] using hCore
  have h₁ : i.floors[1]?.getD 0 = ⌊q₁⌋ ∧
      (w.cutBelow 1 = true ↔ q₁ - (⌊q₁⌋ : ℤ) < (σ.val : ℚ) / p) ∧
      (2 : ℚ) < |(σ.val : ℚ) - p * (q₁ - (⌊q₁⌋ : ℤ))| := by
    simpa only [q₁, zero_add] using hSuffix
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hN₀ : (p : ℚ) * q₀ = n := by
    dsimp [q₀, x]
    rw [div_div_eq_mul_div, one_mul, mul_comm (p : ℚ), div_mul_cancel₀ _ hpQ]
  have hN₁ : (p : ℚ) * q₁ = (1 + 2 * armModeRankSuffix M) * n := by
    have hA : a.upper = 1 + 2 * armModeRankSuffix M := by
      change (lownerArmClass D M u).upper = _
      rw [LownerArmClass.upper, lownerArmClass]
      rfl
    dsimp only [q₁, x]
    rw [hA, div_div_eq_mul_div, mul_comm (p : ℚ), div_mul_cancel₀ _ hpQ]
  have hAbs₀ : |(n : ℚ) - p * q₀| ≤ 2 := by simp [hN₀]
  have hAbs₁ : |((n + 2 * armModeSuffixAt M n : ℕ) : ℚ) - p * q₁| ≤ 2 := by
    rw [hN₁]
    exact armMode_suffix_endpoint_error M hM n
  have hL (j : ℕ) : σ.val + p * j < n ↔ j < B.lower := by
    have h := armFolded_endpoint_lt q₀ n p σ.val j 2 hp (by norm_num) hLeft hRight h₀.2.2 hAbs₀
    simpa only [B, lownerWindowLabelBounds, lownerWindowLabelBound, h₀.1, h₀.2.1] using h
  have hU (j : ℕ) : σ.val + p * j < n + 2 * armModeSuffixAt M n ↔ j < B.upper := by
    have h := armFolded_endpoint_lt q₁ (n + 2 * armModeSuffixAt M n) p σ.val j 2 hp (by norm_num)
      hLeft hRight h₁.2.2 hAbs₁
    simpa only [B, lownerWindowLabelBounds, lownerWindowLabelBound, h₁.1, h₁.2.1] using h
  intro d hd j
  exact armFolded_native_labels n (armModeSuffixAt M n) p σ.val d deleted B hpOdd hd hL hU hDeleted j

/-- One parity of a counted window contributes its exact nominal width,
up to the common bounded number of omitted residues. -/
theorem armClass_good_width {a : LownerArmClass} {i : LownerFormulaIndex} {n p : ℕ}
    {deleted : List ℕ} {w : LownerFormulaWindow} {b : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hb : b < 2)
    (hr : ArmClassCutRead a ((p : ℚ) / n) i) (hw : w ∈ i.groups.windows) :
    let x := (p : ℚ) / n
    (n : ℝ) * (w.weight.eval x : ℝ) -
      (((armResidueBad (armClassPhysicalCuts i x) n p 2 deleted).card : ℝ) + 2) ≤
      ((armClassGoodResidues i n p deleted w b).card : ℝ) := by
  let x := (p : ℚ) / n
  have hB : i.groups.bottom.form.eval x = 0 := by simp [hr.bottom, lownerBottomForm, Form.eval]
  have hT : i.groups.top.form.eval x = x := by simp [hr.top, lownerTopForm, Form.eval]
  obtain ⟨hL, hLU, hU⟩ := armCutWindow_range i.groups x w hr.ordered hw
  rw [hB] at hL
  rw [hT] at hU
  have hN : (n : ℚ) * x = p := by
    simpa only [one_mul, mul_one] using armClass_rank_mul n p hn 1
  have hp' : (n : ℝ) * (w.upper.form.eval x : ℝ) ≤ p := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hU (show (0 : ℚ) ≤ n by positivity)).trans_eq hN
  have h := armGoodResidues_card hp hb (Rat.cast_nonneg.mpr hL) (Rat.cast_le.mpr hLU.le)
    hp' (armResidueBad (armClassPhysicalCuts i x) n p 2 deleted)
  dsimp only
  rw [armCutWindow_weight, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, ← mul_div_assoc]
  exact h

/-- Distinct window and parity pairs retain disjoint subsets of the
actual prime residues. -/
theorem armClass_good_disjoint {a : LownerArmClass} {i : LownerFormulaIndex} {n p : ℕ}
    (deleted : List ℕ) (hr : ArmClassCutRead a ((p : ℚ) / n) i) :
    (Set.univ : Set (Fin i.groups.windows.length × Fin 2)).PairwiseDisjoint
      (fun j => armClassGoodResidues i n p deleted i.groups.windows[j.1.val] j.2.val) := by
  intro f _ g _ hne
  apply Finset.disjoint_left.mpr
  intro σ hf hg
  obtain ⟨_, hpF, hloF, hhiF⟩ := armClass_good_data hf
  obtain ⟨_, hpG, hloG, hhiG⟩ := armClass_good_data hg
  have hIndex : f.1 ≠ g.1 := by
    intro he
    exact hne (Prod.ext he (Fin.ext (hpF.symm.trans hpG)))
  have hs := armCutWindows_ordered i.groups ((p : ℚ) / n) hr.ordered
  have hGap {j k : Fin i.groups.windows.length} (hjk : j < k) :
      (n : ℝ) * (i.groups.windows[j.val].upper.form.eval ((p : ℚ) / n) : ℝ) ≤
        (n : ℝ) * (i.groups.windows[k.val].lower.form.eval ((p : ℚ) / n) : ℝ) :=
    mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (hs.rel_getElem_of_lt j.isLt k.isLt hjk)) (by positivity)
  rcases lt_or_gt_of_ne hIndex with h | h
  · exact ((hhiF.trans_le (hGap h)).trans hloG).false
  · exact ((hhiG.trans_le (hGap h)).trans hloF).false

#print axioms armClass_good_endpoints
#print axioms armClass_good_source_cut
#print axioms armClass_native_window_labels
#print axioms armClass_good_width
#print axioms armClass_good_disjoint

end CatalanCore.Uniform.Content.Generic.UR
