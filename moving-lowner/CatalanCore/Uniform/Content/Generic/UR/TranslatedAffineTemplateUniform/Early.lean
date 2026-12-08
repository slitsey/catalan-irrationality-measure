module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Binding
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Windows
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Binding
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Actual
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineWindowNative
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL LownerAffinePoly

private theorem au_raw_entry_zero (A : TranslatedArmAffineDesign)
    (M : TranslatedArmMode) (hM : M∈A.modes) (u : ℕ) (hu : u∈lownerArmUnits A.shifts)
    (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerAffineClass A M u).geometry.lowerEnd
      (lownerAffineClass A M u).geometry.upperEnd (lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) (hw : w∈i.groups.windows) (j k : ℕ)
    (hj : j∈(armCountedWindowBounds i w).labels 0)
    (hk : k∈(armCountedWindowBounds i w).labels 1)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    (au_poly (affineRawWindowEntry (lownerAffineClass A M u) i w j k)).eval t=0 ↔
      (au_poly (affineRawWindowEntry (lownerAffineClass A M u) i w j k)).eval t0=0 := by
  let a := lownerAffineClass A M u
  let raw := affineRawWindowFrame a i w
  let J := au_border raw
  obtain ⟨jr,hr,hjr⟩ := List.mem_iff_getElem.mp hj
  obtain ⟨kc,hc,hkc⟩ := List.mem_iff_getElem.mp hk
  let ir : Fin raw.rows.length := ⟨jr,by simpa [raw,affineRawWindowFrame] using hr⟩
  let ic : Fin raw.columns.length := ⟨kc,by simpa [raw,affineRawWindowFrame] using hc⟩
  have hp := au_bordered_pools A J (au_key_minor_mem A M hM u hu i hi w hw)
  have he : au_core J ir ic=au_poly (affineRawWindowEntry a i w j k) := by
    rw [au_core_entry]
    simp [raw,affineRawWindowFrame,ir,ic,hjr,hkc,List.get_eq_getElem,
      List.getElem?_map,List.getElem?_eq_getElem hc]
  have h := au_matrix_entry_zero A (au_core J) hp.1 t t0 ht ht0 ir ic
  simpa only [he] using h

private theorem au_actual_entry_eval (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (hUpper : (armCountedWindowBounds i w).upper≤
      ⌈(lownerAffineClass A M u).geometry.upper/(lownerAffineClass A M u).geometry.lowerEnd⌉₊)
    (j k : ℕ) (hj : j<(armCountedWindowBounds i w).upper)
    (hk : k<(armCountedWindowBounds i w).upper) (t : ℚ) (ht : A.PreservesSupport t) :
    let a := lownerAffineClass A M u
    let ar := lownerArmClass (A.specialize t) M u
    (au_poly (affineRawWindowEntry a i w j k)).eval t=
      ((affineDigitScale a:ℚ)*(affineWeightDenominator a.terms:ℚ))*
        lownerBlockEntry (armCountedWindowDigit i w ar.periods ar.prefixes) j k := by
  dsimp only
  rw [au_rawEntry_eval _ i w j k t (fun hNe linear =>
    au_actual_raw_gap A M u i w j k hNe hj hk hUpper linear)]
  have hd (r : ℕ) (hr : r<(armCountedWindowBounds i w).upper) :
      au_evalDigit t (affineRawWindowDigit (lownerAffineClass A M u) i w r)=
      armScaleDigit ((affineDigitScale (lownerAffineClass A M u):ℚ)*
        (affineWeightDenominator (lownerAffineClass A M u).terms:ℚ))
        (armCountedWindowDigit i w (lownerArmClass (A.specialize t) M u).periods
          (lownerArmClass (A.specialize t) M u).prefixes r) := by
    unfold affineRawWindowDigit
    rw [if_pos hr]
    exact au_windowDigit_actual A hA M u i w r t ht
  simp only [lownerBlockEntry,hd j hj,hd k hk,armScaleDigit]
  split <;> ring

private theorem au_actual_entry_zero (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M∈A.modes) (u : ℕ) (hu : u∈lownerArmUnits A.shifts)
    (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerAffineClass A M u).geometry.lowerEnd
      (lownerAffineClass A M u).geometry.upperEnd (lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) (hw : w∈i.groups.windows) (j k : ℕ)
    (hj : j∈(armCountedWindowBounds i w).labels 0)
    (hk : k∈(armCountedWindowBounds i w).labels 1)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    lownerBlockEntry (armCountedWindowDigit i w (lownerArmClass (A.specialize t) M u).periods
      (lownerArmClass (A.specialize t) M u).prefixes) j k=0 ↔
    lownerBlockEntry (armCountedWindowDigit i w (lownerArmClass (A.specialize t0) M u).periods
      (lownerArmClass (A.specialize t0) M u).prefixes) j k=0 := by
  have hb := au_actual_bounds A hA M hM u i hi w hw t ht
  have hj' := ((armCountedWindowBounds i w).mem_labels 0 j hb).mp hj |>.1
  have hk' := ((armCountedWindowBounds i w).mem_labels 1 k hb).mp hk |>.1
  have he := au_raw_entry_zero A M hM u hu i hi w hw j k hj hk t t0 ht ht0
  rw [au_actual_entry_eval A hA M u i w (au_actual_upper A hA M hM u i hi w) j k hj' hk'
      t (au_preservesSupport A t ht),
    au_actual_entry_eval A hA M u i w (au_actual_upper A hA M hM u i hi w) j k hj' hk'
      t0 (au_preservesSupport A t0 ht0)] at he
  constructor
  · intro hz
    have hp := he.mp (by rw [hz,mul_zero])
    exact (mul_eq_zero.mp hp).resolve_left (au_window_scale_ne_zero A M u)
  · intro hz
    have hp := he.mpr (by rw [hz,mul_zero])
    exact (mul_eq_zero.mp hp).resolve_left (au_window_scale_ne_zero A M u)

private theorem au_early_congr (xs ys : List ℕ) (digits digits0 : ℕ → LownerDigit)
    (early : ℕ → Bool)
    (h : ∀ j∈xs, ∀ k∈ys, lownerBlockEntry digits j k=0 ↔ lownerBlockEntry digits0 j k=0) :
    lownerArmEarlyCount digits early xs ys=lownerArmEarlyCount digits0 early xs ys := by
  unfold lownerArmEarlyCount
  apply congrArg List.length
  apply List.filter_congr
  intro k hk
  have he : (xs.all fun j => lownerBlockEntry digits j k == 0)=
      (xs.all fun j => lownerBlockEntry digits0 j k == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,beq_iff_eq]
    constructor
    · intro hh j hj
      exact (h j hj k hk).mp (hh j hj)
    · intro hh j hj
      exact (h j hj k hk).mpr (hh j hj)
  rw [he]

#print axioms au_actual_entry_zero
#print axioms au_early_congr
end CatalanCore.Uniform.Content.Generic.UR
