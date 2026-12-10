module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Candidates
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.IndexBounds
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.KernelScale
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Windows
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.KernelScale
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.IndexBounds
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Profiles
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Candidates
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL LownerAffinePoly

private noncomputable def au_actualCount (A : TranslatedArmAffineDesign)
    (M : TranslatedArmMode) (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (T : ℚ) : LownerArmWindowCount :=
  let ar := lownerArmClass (A.specialize T) M u
  armCountedWindowCount i w ar.periods (ar.heads.map LownerArmHead.label) ar.prefixes

/-- A simple design has reached order one, so its counts use both held sides. -/
private theorem au_actual_paired (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (T : ℚ) (hT : A.PreservesSupport T) : (au_actualCount A M u i w T).paired = true := by
  change lownerArmPaired (lownerArmClass (A.specialize T) M u).prefixes = true
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (A.specialize_covers hA T hT).2.1
  obtain ⟨head, _, _, hm⟩ := armClass_collected_source (A.specialize T) M u t ht
  rw [A.collectedTerms_specialize T hT] at ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  unfold lownerArmPaired LownerArmClass.prefixes
  rw [List.any_map]
  exact List.any_eq_true.mpr ⟨_, hm, by simp [(hA.2.2.2.1 t' ht').2.2]⟩

private theorem au_actual_meaning (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (hBounds : (armCountedWindowBounds i w).lower≤(armCountedWindowBounds i w).upper)
    (hUpper : (armCountedWindowBounds i w).upper≤
      ⌈(lownerAffineClass A M u).geometry.upper/(lownerAffineClass A M u).geometry.lowerEnd⌉₊)
    (T : ℚ) (hT : A.PreservesSupport T) :
    let F := affineRawWindowFrame (lownerAffineClass A M u) i w
    let J := au_border F
    LownerJointKernelMeaning ((au_core J).map (Polynomial.evalRingHom T))
      (fun j => ((au_bottomMass J.transpose j).eval T,(au_bottomValue J.transpose j).eval T))
      (fun j => ((au_bottomMass J j).eval T,(au_bottomValue J j).eval T))
      ((au_actualCount A M u i w T).columns.moments,(au_actualCount A M u i w T).rows.moments) := by
  dsimp only
  let a := lownerAffineClass A M u
  let ar := lownerArmClass (A.specialize T) M u
  let b := armCountedWindowBounds i w
  let V := armCountedWindowDigit i w ar.periods ar.prefixes
  let F : LownerJointFrame ℚ := ⟨(b.labels 1).map (fun j => (1,(V j).value)),
    (b.labels 0).map fun j => ⟨(1,(V j).value),(b.labels 1).map (lownerBlockEntry V j)⟩⟩
  let raw := affineRawWindowFrame a i w
  let J := au_border raw
  let c : ℚ := (affineDigitScale a:ℚ)*(affineWeightDenominator a.terms:ℚ)
  have hFrame := (au_border_frame raw (au_rawFrame_WF a i w) T).trans
    (au_rawFrame_eval A hA M u i w hBounds hUpper T hT)
  have hm := au_kernel_of_scaled_frame ((au_core J).map (Polynomial.evalRingHom T))
    (fun j => ((au_bottomMass J.transpose j).eval T,(au_bottomValue J.transpose j).eval T))
    (fun j => ((au_bottomMass J j).eval T,(au_bottomValue J j).eval T))
    F c (au_window_scale_ne_zero A M u) hFrame
  have hCount := armCountedWindow_count_eq i w ar.periods
    (ar.heads.map LownerArmHead.label) ar.prefixes hBounds
  have hPair := congrArg (fun s : LownerArmWindowCount =>
    (s.columns.moments,s.rows.moments)) hCount
  change ((au_actualCount A M u i w T).columns.moments,
    (au_actualCount A M u i w T).rows.moments)=lownerJointMoments F at hPair
  rw [← hPair] at hm
  exact hm

#print axioms au_actual_meaning
end CatalanCore.Uniform.Content.Generic.UR
