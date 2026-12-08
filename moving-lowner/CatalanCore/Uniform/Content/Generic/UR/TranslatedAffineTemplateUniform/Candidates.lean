module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Profiles
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Projective
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Windows
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Profiles
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL

private structure AUWindowModel (A : TranslatedArmAffineDesign)
    (count : ℚ → LownerArmWindowCount) where
  columns : AUSideModel A (fun t => (count t).columns)
  rows : AUSideModel A (fun t => (count t).rows)
  weight : ∀ t t0, (count t).weight=(count t0).weight
  column_early : ∀ t t0, t∉translatedAffineExceptionalSlopes A →
    t0∉translatedAffineExceptionalSlopes A → (count t).columns.early=(count t0).columns.early
  row_early : ∀ t t0, t∉translatedAffineExceptionalSlopes A →
    t0∉translatedAffineExceptionalSlopes A → (count t).rows.early=(count t0).rows.early
  paired : ∀ t t0, t∉translatedAffineExceptionalSlopes A →
    t0∉translatedAffineExceptionalSlopes A → (count t).paired=(count t0).paired

private noncomputable def au_zeroFraction (A : TranslatedArmAffineDesign) : AUFraction A := by
  classical
  exact ⟨0,1,by simp [au_minorPool],by simp [au_minorPool],one_ne_zero⟩

private theorem au_levels_fraction {ω : Type*} (A : TranslatedArmAffineDesign)
    (ws : List ω) (count : ω → ℚ → LownerArmWindowCount)
    (models : ∀ w∈ws, AUWindowModel A (count w)) (t : ℚ)
    (ht : t∉translatedAffineExceptionalSlopes A) (z : ℚ)
    (hz : z∈au_rawLevels (ws.map (fun w => count w t))) :
    ∃ f : AUFraction A, au_fractionEval t f=z := by
  simp only [au_rawLevels,List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact ⟨au_zeroFraction A,by simp [au_fractionEval,au_zeroFraction]⟩
  · obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hz with hc | hr
    · exact au_model_fraction (models w hw).columns t z ht (Option.mem_toList.mp hc)
    · exact au_model_fraction (models w hw).rows t z ht (Option.mem_toList.mp hr)

private theorem au_model_window_congr (A : TranslatedArmAffineDesign)
    (count : ℚ → LownerArmWindowCount) (model : AUWindowModel A count)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) (levels : List ℚ)
    (hLevels : ∀ z∈levels, ∃ f : AUFraction A, au_fractionEval t0 f=z) :
    AUWindowCongruence (au_projectiveMap A t t0) levels (count t0) (count t) := by
  refine ⟨model.weight t0 t,au_model_length model.columns t0 t ht0 ht,
    au_model_length model.rows t0 t ht0 ht,
    au_model_level model.columns t t0 ht ht0,au_model_level model.rows t t0 ht ht0,?_,
    au_model_levelInf model.columns t t0 ht ht0,au_model_levelInf model.rows t t0 ht ht0,
    au_model_heldInf model.columns t t0 ht ht0,au_model_heldInf model.rows t t0 ht ht0,
    model.paired t0 t ht0 ht⟩
  intro z hz
  obtain ⟨f,hf⟩ := hLevels z hz
  have hMap : au_projectiveMap A t t0 z=au_fractionEval t f := by
    rw [← hf,au_projectiveMap_fraction A t t0 ht ht0]
  have hc := au_model_held model.columns t t0 ht ht0 f
  have hr := au_model_held model.rows t t0 ht ht0 f
  rw [hf,← hMap] at hc hr
  have hz0 : au_projectiveMap A t t0 z=0 ↔ z=0 := by
    rw [hMap,← hf]
    exact au_ratio_zero_iff A f.p f.q f.hp f.hq f.hn t t0 ht ht0
  simp only [LownerArmWindowCount.restricted,hc,hr,hz0,
    model.column_early t t0 ht ht0,model.row_early t t0 ht ht0,model.paired t t0 ht ht0]

private theorem au_forall_map {ω β γ : Type*} (ws : List ω) (f : ω → β) (g : ω → γ)
    (R : β → γ → Prop) (h : ∀ w∈ws, R (f w) (g w)) :
    List.Forall₂ R (ws.map f) (ws.map g) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    exact .cons (h w List.mem_cons_self) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

private theorem au_models_candidateForms {ω : Type*} (A : TranslatedArmAffineDesign)
    (ws : List ω) (count : ω → ℚ → LownerArmWindowCount)
    (models : ∀ w∈ws, AUWindowModel A (count w)) (debit : ℚ)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    lownerArmCandidateForms debit (ws.map (fun w => count w t0))=
      lownerArmCandidateForms debit (ws.map (fun w => count w t)) := by
  have hLevels := au_levels_fraction A ws count models t0 ht0
  apply au_candidateForms_congr debit _ _ (au_projectiveMap A t t0)
    (au_projectiveMap_zero A t t0)
  · apply au_forall_map
    intro w hw
    exact au_model_window_congr A (count w) (models w hw) t t0 ht ht0 _ hLevels
  · intro a ha b hb
    obtain ⟨f,hf⟩ := hLevels a ha
    obtain ⟨g,hg⟩ := hLevels b hb
    rw [← hf,← hg]
    exact au_projectiveMap_eq_iff A t t0 ht ht0 f g

#print axioms au_models_candidateForms
end CatalanCore.Uniform.Content.Generic.UR
