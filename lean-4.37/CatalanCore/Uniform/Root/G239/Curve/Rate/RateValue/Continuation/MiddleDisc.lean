module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.PhysicalChart
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Set

theorem ChartRootModel.middle_error {t : NodeParameter} {k : Fin 4} {a h : ℝ} {p : ℕ} {U : Kernel.Poly}
    (M : ChartRootModel (familyData t) k a h p U) :
    ‖chartPhysical k a h p M.value (1/2)-chartPhysical k a h p (inputFunction U) (1/2)‖≤
      ‖((1/2:ℝ):ℂ)^(2*p)‖/1000000 := by
  have he : chartPhysical k a h p M.value (1/2)-chartPhysical k a h p (inputFunction U) (1/2)=
      ((1/2:ℝ):ℂ)^(2*p)*(M.value (1/2)-inputFunction U (1/2)) := by
    unfold chartPhysical
    ring
  rw [he,norm_mul]
  calc
    _≤‖((1/2:ℝ):ℂ)^(2*p)‖*(1/1000000) :=
      mul_le_mul_of_nonneg_left (M.close (1/2) (by constructor <;> norm_num)).le (norm_nonneg _)
    _=_ := by ring

theorem ChartRootModel.middle_unique {t : NodeParameter} {k : Fin 4} {a h : ℝ} {p : ℕ} {U : Kernel.Poly}
    (M : ChartRootModel (familyData t) k a h p U) (hh : 0<h) (hp : 0<p)
    (hscale : (1/100:ℝ)≤‖((1/2:ℝ):ℂ)^(2*p)‖) (y : ℂ)
    (hy : (familyData t).G y (infinityPath a h p (1/2))=0)
    (hclose : ‖y-chartPhysical k a h p (inputFunction U) (1/2)‖≤1/1000000) :
    y=chartPhysical k a h p M.value (1/2) := by
  apply M.physical_unique hh hp (1/2) (by constructor <;> norm_num) y hy
  have he : (y-Source.physicalReference k (infinityPath a h p (1/2)))/((1/2:ℝ):ℂ)^(2*p)-inputFunction U (1/2)=
      (y-chartPhysical k a h p (inputFunction U) (1/2))/((1/2:ℝ):ℂ)^(2*p) := by
    unfold chartPhysical
    field_simp
    <;> ring
  rw [he,norm_div]
  apply (div_le_iff₀ (by linarith : (0:ℝ)<‖((1/2:ℝ):ℂ)^(2*p)‖)).mpr
  linarith

#print axioms ChartRootModel.middle_unique
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
