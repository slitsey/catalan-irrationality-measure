module

public import CatalanCore.Uniform.Decay.Class.ClassDData
public import CatalanCore.Uniform.NV.Mech.Lowner

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class

open Filter Polynomial

/-- A balanced rational step for the values and diagonal of a Class D design.
The last field bounds the Löwner deletion on the design's own index. -/
structure ClassDDesign.LownerStep (D : ClassDDesign) where
  shift : ℕ
  shift_pos : 0 < shift
  numerator : ℕ → ℚ[X]
  denominator : ℕ → ℚ[X]
  denominator_degree : ∀ r, 2 ≤ (denominator r).natDegree
  balanced : ∀ r, (numerator r).natDegree ≤ (denominator r).natDegree - 2
  regular : ∀ r a : ℕ, (denominator r).eval (a : ℚ) ≠ 0
  stepData : ∀ (r : ℕ) (x : ℚ), NV.StepData shift (denominator r) (numerator r)
    (NV.onNaturals (D.value r)) (NV.onNaturals fun a => x - D.diagonal r a)
  nonsummable : ∀ r, NV.NonsummableStep (shift : ℚ) (denominator r) (numerator r)
  visible : ∀ᶠ r : ℕ in atTop,
    1 ≤ (D.geometry r).C.card + (D.geometry r).k ∧
      NV.componentCount ((D.geometry r).C ∪ (D.geometry r).X' ∪ (D.geometry r).Y') shift +
        (denominator r).natDegree ≤ (D.geometry r).C.card + 3
  depth_le : ∀ᶠ r : ℕ in atTop,
    ((denominator r).natDegree +
      NV.componentCount ((D.geometry r).C ∪ (D.geometry r).X' ∪ (D.geometry r).Y') shift +
      NV.componentCount (D.geometry r).C shift - 2) / 2 ≤ D.depth r

private def ClassDDesign.LownerStep.description {D : ClassDDesign} (step : D.LownerStep) :
    LownerShiftDescription where
  centre := D.centre
  stride := D.stride
  stride_pos := D.stride_pos
  shift := step.shift
  shift_pos := step.shift_pos
  geometry := D.geometry
  numerator := step.numerator
  denominator := step.denominator
  denominator_degree := step.denominator_degree
  balanced := step.balanced
  regular := step.regular
  value := D.value
  diagonal := D.diagonal
  stepData := step.stepData
  nonsummable := step.nonsummable
  visible := step.visible

/-- At each sufficiently large design step, a full or paired-deleted member
of the native Class D family avoids each rational input. -/
theorem classD_hasNV0_of_lownerStep (D : ClassDDesign) (step : D.LownerStep) :
    HasNV0 D.familyOf (fun i => i.1) := by
  let S := step.description
  obtain ⟨R, hR⟩ := lowner_hasNV0 S
  obtain ⟨R', hR'⟩ := eventually_atTop.mp step.depth_le
  refine ⟨max R R', ?_⟩
  intro r hr x
  obtain ⟨i, hi, hscale, hnz⟩ := hR r ((le_max_left _ _).trans hr) x
  have hre : i.1 = r := hscale
  have hdepth : S.depth r ≤ D.depth r := hR' r ((le_max_right _ _).trans hr)
  refine ⟨i, ?_, hre, hnz⟩
  change (D.geometry i.1).C.card - i.2.card ≤ S.depth i.1 at hi
  change (D.geometry i.1).C.card - i.2.card ≤ D.depth i.1
  exact hi.trans (hre.symm ▸ hdepth)

/-- The same rationally recentered Class D members supply the nonvanishing
window in the physical scale used for content and decay. -/
theorem classD_nvWindow_of_lownerStep (D : ClassDDesign) (step : D.LownerStep)
    {μ a b : ℝ} (ha : 0 < a) (hab : a < b) : NVWindow D.familyOf D.nativeScale μ a b :=
  nvWindow_of_nv0_period D.stride_pos (fun _ _ => rfl) (classD_hasNV0_of_lownerStep D step) ha hab

end CatalanCore.Uniform.Decay.Class

#print axioms CatalanCore.Uniform.Decay.Class.classD_hasNV0_of_lownerStep
#print axioms CatalanCore.Uniform.Decay.Class.classD_nvWindow_of_lownerStep
