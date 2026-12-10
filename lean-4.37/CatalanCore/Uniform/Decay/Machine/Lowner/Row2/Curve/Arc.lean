module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Row2
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
open Set MeasureTheory Numbers

/-- The deck-transformed upper arc, oriented from the positive real J lift
to the tip, so its marked potential has derivative +i. -/
structure ArcData (v : Values) (j : ℝ) where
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
  start : lift a = (Primitive.w v.xi v.eta j : ℂ)
  tip : lift b = Complex.I
  moments : Trace.Moments v.xi v.eta Energy.row2Charges
  potential_continuous : ContinuousOn (fun t => Trace.potential v.xi v.eta Energy.row2Charges (lift t)) (Icc a b)
  potential_derivative : ∀ t ∈ Ioo a b,
    HasDerivAt (fun t => Trace.potential v.xi v.eta Energy.row2Charges (lift t)) Complex.I t
  projection_nonneg : ∀ t ∈ Ioc a b, 0 ≤ (CoverAux.projection v.xi v.eta (lift t)).im

namespace ArcData
noncomputable def γ {v : Values} {j : ℝ} (A : ArcData v j) (t : ℝ) : ℂ :=
  CoverAux.projection v.xi v.eta (A.lift t)
noncomputable def dγ {v : Values} {j : ℝ} (A : ArcData v j) (t : ℝ) : ℂ :=
  Primitive.projectionDerivative v.eta (A.lift t)*A.dLift t
noncomputable def W {v : Values} {j : ℝ} (A : ArcData v j) (t : ℝ) : ℂ :=
  Trace.potential v.xi v.eta Energy.row2Charges (A.lift t)
noncomputable def V {v : Values} {j : ℝ} (A : ArcData v j) (t : ℝ) : ℂ :=
  Primitive.complexV v.xi v.eta Energy.row2Charges (A.lift t)

theorem γ_measurable {v : Values} {j : ℝ} (A : ArcData v j) : Measurable A.γ := by
  unfold γ CoverAux.projection
  have hm := A.measurable
  fun_prop

theorem γ_continuous {v : Values} {j : ℝ} (A : ArcData v j) :
    ContinuousOn A.γ (Icc A.a A.b) := by
  intro t ht
  have hc := (Primitive.projection_hasDerivAt v.xi v.eta (A.closed ht).2).continuousAt
  exact hc.comp_continuousWithinAt (A.continuous t ht)

theorem γ_derivative {v : Values} {j : ℝ} (A : ArcData v j) :
    ∀ t ∈ Ioo A.a A.b, HasDerivAt A.γ (A.dγ t) t := by
  intro t ht
  have hh := (Primitive.projection_hasDerivAt v.xi v.eta (CoverAux.upper_ne_zero (A.upper t ht))).scomp t (A.derivative t ht)
  convert hh using 1 <;> first | rfl | simp only [γ,dγ,Function.comp_def,smul_eq_mul,mul_comm]

theorem V_continuous {v : Values} {j : ℝ} (A : ArcData v j) (hv : AlgebraicN1 v) :
    ContinuousOn A.V (Icc A.a A.b) :=
  Primitive.complexV_comp_continuousOn v.xi v.eta Energy.row2Charges hv.eta_pos A.continuous A.closed

theorem V_derivative {v : Values} {j : ℝ} (A : ArcData v j) (hv : AlgebraicN1 v) :
    ∀ t ∈ Ioo A.a A.b, HasDerivAt A.V (A.W t*A.dγ t) t := by
  intro t ht
  exact Primitive.complexV_comp_hasDerivAt v.xi v.eta Energy.row2Charges hv.eta_pos
    (A.derivative t ht) (A.upper t ht)

theorem tip_W {v : Values} {j : ℝ} (A : ArcData v j) (hv : AlgebraicN1 v) : A.W A.b = 0 := by
  rw [W,A.tip,Trace.potential_I _ _ _ hv.eta_pos A.moments]

theorem tip_V {v : Values} {j : ℝ} (A : ArcData v j) : A.V A.b = 0 :=
  Primitive.complexV_tip_of_eq v.xi v.eta Energy.row2Charges A.tip

theorem start_γ {v : Values} {j : ℝ} (A : ArcData v j) (hv : AlgebraicN1 v) : A.γ A.a = (j:ℂ) := by
  rw [γ,A.start,Trace.projection_real_coordinate _ _ _ hv.eta_pos]

theorem start_W {v : Values} {j : ℝ} (A : ArcData v j) (hv : AlgebraicN1 v)
    (hj : Energy.row2U v j=0) : (A.W A.a).re = 0 := by
  rw [W,A.start,Trace.potential_real_re _ _ _ _ hv.eta_pos]
  exact hj

theorem start_V {v : Values} {j : ℝ} (A : ArcData v j) (hv : AlgebraicN1 v) :
    (A.V A.a).re = Energy.row2V v j :=
  Primitive.complexV_endpoint_re v.xi v.eta Energy.row2Charges hv.eta_pos A.moments A.start
end ArcData
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
