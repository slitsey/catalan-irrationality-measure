module
public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Plane
public import CatalanCore.Uniform.Root.ClassDPlaneUniformContent
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
import all CatalanCore.Uniform.Root.ClassDPlaneUniformContent
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxHeartbeats 0

/-!
# R1: from the generic value to one affine class

The `hIdentity` route of `ClassDAffineContentBridge` is replaced by the plane theorem: for every
support-preserving `T`, the generic value `v` of `planeGenericValue` is at most the value of the
specialized template, so the measure follows from `v` alone.
-/

namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity
open Filter CatalanCore.Uniform.ClassD CatalanCore.Uniform.Decay.Class

/-- The plane theorem in the design's form: the generic value is below the template value of the
specialized design at every support-preserving `T`. -/
theorem translatedAffine_template_value_ge_symbolic (A : TranslatedArmAffineDesign)
    (hA : A.SimpleCovers) (T : ℚ) (hT : A.PreservesSupport T) {v : ClosedExpr}
    (hv : PlaneSymbolic.planeGenericValue A = some v) :
    (v.eval : ℝ) ≤ translatedPlaneTemplateValue translatedType.template (A.specialize T) := by
  have hD := A.specialize_covers hA T hT
  have hn := classIntegrateC_success (translatedType.conductor (A.specialize T))
    (translatedType.template (A.specialize T).compile) (translatedType.window (A.specialize T))
    (translatedType.tail_ok (A.specialize T) hD)
  cases h : classIntegrateC (translatedType.conductor (A.specialize T))
      (translatedType.template (A.specialize T).compile)
      (translatedType.window (A.specialize T)) with
  | none => exact False.elim (hn h)
  | some e =>
    rw [uniformCarrierValue _ hD e h]
    exact PlaneSymbolic.translatedAffine_template_integral_ge_symbolic A hA T hT hv h

/-- **The generic measure bridge.**  The irrationality measure of the affine class at every
support-preserving `T` follows from the generic value `v`: no representative, no exceptional set. -/
theorem affineGenericMeasure (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers) (T : ℚ)
    (hT : A.PreservesSupport T) (hD : (A.specialize T).Covers) {v : ClosedExpr}
    (hv : PlaneSymbolic.planeGenericValue A = some v)
    (lattice : ArmCarrierLattice (A.specialize T))
    (degree_ge : 2 ≤ (armRationalCarrier (A.specialize T) hD lattice).effectiveStepDegree)
    (degree_le : (armRationalCarrier (A.specialize T) hD lattice).effectiveStepDegree / 2 ≤
      (A.specialize T).depth)
    {decay rho mu x : ℝ} {c : ℚ}
    (hDecay : HasScaledDecayD (classDPositiveFamily (armClassDCarrier (A.specialize T) hD lattice))
      (armClassDCarrier (A.specialize T) hD lattice).nativeScale 2 decay rho)
    (hc : c ≠ 0) (hCentre : (armClassDCarrier (A.specialize T) hD lattice).centre = (c : ℝ) * x)
    (hGap : 0 < decay + v.eval) (hRho : 0 < rho) (hMu : rho / (decay + v.eval) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-mu) < |x - (p : ℝ) / q| := by
  have hn := classIntegrateC_success (translatedType.conductor (A.specialize T))
    (translatedType.template (A.specialize T).compile) (translatedType.window (A.specialize T))
    (translatedType.tail_ok (A.specialize T) hD)
  cases h : classIntegrateC (translatedType.conductor (A.specialize T))
      (translatedType.template (A.specialize T).compile)
      (translatedType.window (A.specialize T)) with
  | none => exact False.elim (hn h)
  | some ed =>
    have hle : v.eval ≤ ed.eval :=
      PlaneSymbolic.translatedAffine_template_integral_ge_symbolic A hA T hT hv h
    have hValue : (translatedType.rootValue (A.specialize T) ed).eval = ed.eval := by
      rw [ConstructionType.rootValue_eval]
      have hz (p : ℕ) : translatedType.specialRate (A.specialize T) p = 0 := rfl
      simp only [hz, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hGap' : 0 < decay + ed.eval := by linarith
    have hMu' : rho / (decay + ed.eval) < mu :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left hRho.le hGap (by linarith)) hMu
    exact translated_design_measure_at_named_centre (A.specialize T) hD lattice degree_ge degree_le
      h hDecay hc hCentre (by simpa only [hValue] using hGap') hRho
      (by simpa only [hValue] using hMu')

#print axioms translatedAffine_template_value_ge_symbolic
#print axioms affineGenericMeasure
end CatalanCore.Uniform.Content.Generic.UR
