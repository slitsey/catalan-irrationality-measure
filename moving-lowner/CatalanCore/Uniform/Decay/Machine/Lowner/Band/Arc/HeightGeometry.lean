module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDefs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc.HeightArc
open Set Complex MeasureTheory
variable {ξ η : ℝ} {W : ℂ → ℂ} {endpoint : ℂ} (B : BandArc.HeightArc ξ η W endpoint)
 theorem gamma_measurable : Measurable B.gamma := by
  unfold BandArc.HeightArc.gamma CoverAux.projection
  have hm := B.measurable
  fun_prop
 theorem gamma_continuous : ContinuousOn B.gamma (Icc B.a B.b) := by
  intro t ht
  exact (Primitive.projection_hasDerivAt ξ η (B.closed ht).2).continuousAt.comp_continuousWithinAt
    (B.continuous t ht)
noncomputable def dGamma (t : ℝ) : ℂ := Primitive.projectionDerivative η (B.lift t)*B.dLift t
 theorem gamma_derivative : ∀ t ∈ Ioo B.a B.b, HasDerivAt B.gamma (B.dGamma t) t := by
  intro t ht
  have hd := (Primitive.projection_hasDerivAt ξ η (CoverAux.upper_ne_zero (B.upper t ht))).scomp t (B.derivative t ht)
  convert hd using 1 <;> first | rfl | simp only [BandArc.HeightArc.gamma,dGamma,Function.comp_def,smul_eq_mul,mul_comm]
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc.HeightArc


