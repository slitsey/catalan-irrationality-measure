module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.ArcMeasure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set MeasureTheory

/-- Physical lift data for arbitrary finite charges, before choosing a row. -/
structure LiftArc (xi eta : ℝ) (charges : List (ℝ × ℝ)) (J : ℝ) where
  a : ℝ
  b : ℝ
  le : a ≤ b
  lift : ℝ → ℂ
  dLift : ℝ → ℂ
  measurable : Measurable lift
  continuous : ContinuousOn lift (Icc a b)
  closed : MapsTo lift (Icc a b) Primitive.closedUpperPunctured
  upper : ∀ t ∈ Ioo a b, 0 < (lift t).im
  derivative : ∀ t ∈ Ioo a b, HasDerivAt lift (dLift t) t
  start : lift a = (Primitive.w xi eta J : ℂ)
  tip : lift b = Complex.I
  moments : Trace.Moments xi eta charges
  W_continuous : ContinuousOn (fun t => Trace.potential xi eta charges (lift t)) (Icc a b)
  W_derivative : ∀ t ∈ Ioo a b,
    HasDerivAt (fun t => Trace.potential xi eta charges (lift t)) Complex.I t
  nonnegative : ∀ t ∈ Ioc a b, 0 ≤ (CoverAux.projection xi eta (lift t)).im

namespace LiftArc
variable {xi eta J : ℝ} {charges : List (ℝ × ℝ)}
noncomputable def gamma (A : LiftArc xi eta charges J) : ℝ → ℂ :=
  fun t => CoverAux.projection xi eta (A.lift t)
noncomputable def dGamma (A : LiftArc xi eta charges J) : ℝ → ℂ :=
  fun t => Primitive.projectionDerivative eta (A.lift t)*A.dLift t

 theorem gamma_measurable (A : LiftArc xi eta charges J) : Measurable A.gamma := by
  unfold gamma CoverAux.projection
  have hm := A.measurable
  fun_prop

 theorem gamma_continuous (A : LiftArc xi eta charges J) : ContinuousOn A.gamma (Icc A.a A.b) := by
  intro t ht
  exact (Primitive.projection_hasDerivAt xi eta (A.closed ht).2).continuousAt.comp_continuousWithinAt
    (A.continuous t ht)

 theorem gamma_derivative (A : LiftArc xi eta charges J) :
    ∀ t ∈ Ioo A.a A.b, HasDerivAt A.gamma (A.dGamma t) t := by
  intro t ht
  have hd := (Primitive.projection_hasDerivAt xi eta (CoverAux.upper_ne_zero (A.upper t ht))).scomp t (A.derivative t ht)
  convert hd using 1 <;> first | rfl | simp only [gamma,dGamma,Function.comp_def,smul_eq_mul,mul_comm]

/-- Integration by parts uses the actual complex V, with its tip normalization. -/
 theorem moment (A : LiftArc xi eta charges J) (he : 0 < eta)
    (hJ : Primitive.U xi eta charges J=0) :
    (∫ t in A.a..A.b, (A.gamma t).im) = -Primitive.V xi eta charges J := by
  let W : ℝ → ℂ := fun t => Trace.potential xi eta charges (A.lift t)
  let V : ℝ → ℂ := fun t => Primitive.complexV xi eta charges (A.lift t)
  have hVc : ContinuousOn V (Icc A.a A.b) :=
    Primitive.complexV_comp_continuousOn xi eta charges he A.continuous A.closed
  have hVd : ∀ t ∈ Ioo A.a A.b, HasDerivAt V (W t*A.dGamma t) t := by
    intro t ht
    exact Primitive.complexV_comp_hasDerivAt xi eta charges he (A.derivative t ht) (A.upper t ht)
  have htip : W A.b=0 := by
    rw [show W A.b=Trace.potential xi eta charges (A.lift A.b) by rfl,A.tip,
      Trace.potential_I _ _ _ he A.moments]
  have hstart : (A.gamma A.a).im=0 := by
    rw [gamma,A.start,Trace.projection_real_coordinate _ _ _ he]
    rfl
  have hWstart : (W A.a).re=0 := by
    change (Trace.potential xi eta charges (A.lift A.a)).re=0
    rw [A.start,Trace.potential_real_re _ _ _ _ he,hJ]
  have hm := Energy.arc_moment_tip A.le A.gamma_continuous A.W_continuous hVc
    A.gamma_derivative A.W_derivative hVd
    ((A.gamma_continuous.mul continuousOn_const).intervalIntegrable_of_Icc A.le)
    htip (Primitive.complexV_tip_of_eq xi eta charges A.tip) hstart hWstart
  rw [Primitive.complexV_endpoint_re xi eta charges he A.moments A.start] at hm
  exact hm
end LiftArc
#print axioms LiftArc.moment
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
