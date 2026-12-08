module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Actual
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Windows
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.IndexBounds
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Profiles
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Actual
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL LownerAffinePoly

private theorem au_actual_bounds (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M∈A.modes) (u : ℕ) (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerAffineClass A M u).geometry.lowerEnd
      (lownerAffineClass A M u).geometry.upperEnd (lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) (hw : w∈i.groups.windows)
    (t : ℚ) (ht : t∉translatedAffineExceptionalSlopes A) :
    (armCountedWindowBounds i w).lower≤(armCountedWindowBounds i w).upper := by
  have hs := au_preservesSupport A t ht
  have hmc : M.Covers (A.specialize t).shifts := by
    rw [A.specialize_shifts t hs]
    exact hA.2.2.2.2.2.2 M hM
  have hg := congrArg (fun a : LownerArmClass => lownerLiveIndices a.lowerEnd a.upperEnd a.cuts [])
    (au_geometry_specialize A t hs M u)
  change lownerLiveIndices (lownerArmClass (A.specialize t) M u).lowerEnd
    (lownerArmClass (A.specialize t) M u).upperEnd (lownerArmClass (A.specialize t) M u).cuts []=_ at hg
  apply au_live_bounds (A.specialize t) M u hmc i _ w hw
  rw [hg]
  exact hi

private theorem au_actual_upper (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M∈A.modes) (u : ℕ) (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerAffineClass A M u).geometry.lowerEnd
      (lownerAffineClass A M u).geometry.upperEnd (lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) :
    (armCountedWindowBounds i w).upper≤
      ⌈(lownerAffineClass A M u).geometry.upper/(lownerAffineClass A M u).geometry.lowerEnd⌉₊ := by
  apply au_live_window_upper _ _ i hi w
  change 0<1+2*(M.suffix/(1-M.suffix))
  have hp := armModeRankSuffix_pos M (hA.2.2.2.2.2.2 M hM)
  change 0<M.suffix/(1-M.suffix) at hp
  linarith

private noncomputable def au_actual_models (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M∈A.modes) (u : ℕ) (hu : u∈lownerArmUnits A.shifts)
    (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerAffineClass A M u).geometry.lowerEnd
      (lownerAffineClass A M u).geometry.upperEnd (lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) (hw : w∈i.groups.windows) :
    AUSideModel A (fun t => (au_actualCount A M u i w t).columns) ×
      AUSideModel A (fun t => (au_actualCount A M u i w t).rows) := by
  let raw := affineRawWindowFrame (lownerAffineClass A M u) i w
  let J := au_border raw
  have hj : au_minors J⊆au_minorPool A := au_key_minor_mem A M hM u hu i hi w hw
  have hp := au_bordered_pools A J hj
  refine ⟨⟨raw.rows.length,raw.columns.length,au_core J,
      au_bottomMass J,au_bottomValue J,hp.1,hp.2.1,hp.2.2.1,?_⟩,
    ⟨raw.columns.length,raw.rows.length,au_core J.transpose,
      au_bottomMass J.transpose,au_bottomValue J.transpose,
      hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2,?_⟩⟩
  · intro t ht
    obtain ⟨dc,dr,ec,er,he⟩ := au_actual_meaning A hA M u i w
      (au_actual_bounds A hA M hM u i hi w hw t ht) (au_actual_upper A hA M hM u i hi w)
      t (au_preservesSupport A t ht)
    exact ⟨dc,ec,congrArg Prod.fst he⟩
  · intro t ht
    obtain ⟨dc,dr,ec,er,he⟩ := au_actual_meaning A hA M u i w
      (au_actual_bounds A hA M hM u i hi w hw t ht) (au_actual_upper A hA M hM u i hi w)
      t (au_preservesSupport A t ht)
    exact ⟨dr,er,congrArg Prod.snd he⟩

private theorem au_matrix_entry_zero (A : TranslatedArmAffineDesign) {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) (Polynomial ℚ)) (hB : au_minors B⊆au_minorPool A)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) (i : Fin r) (j : Fin c) :
    (B i j).eval t=0 ↔ (B i j).eval t0=0 := by
  let er : Fin 1 ↪ Fin r := ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩
  let ec : Fin 1 ↪ Fin c := ⟨fun _ => j,fun a b _ => Subsingleton.elim a b⟩
  have h := au_matrix_minor_zeros A B hB t t0 ht ht0 1 er ec
  simp only [Matrix.det_fin_one,Matrix.submatrix_apply,Matrix.map_apply,
    Polynomial.coe_evalRingHom] at h
  exact h

#print axioms au_actual_models
#print axioms au_matrix_entry_zero
end CatalanCore.Uniform.Content.Generic.UR
