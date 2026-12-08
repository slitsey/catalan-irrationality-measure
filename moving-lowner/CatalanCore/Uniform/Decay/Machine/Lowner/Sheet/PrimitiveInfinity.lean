module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseInfinity

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def logSlope (ξ η x : ℝ) : ℂ → ℂ := dslope (fun ζ => Complex.log (ratioInfinity ξ η x ζ)) 0

theorem logSlope_analyticAt (ξ η x : ℝ) : AnalyticAt ℂ (logSlope ξ η x) 0 :=
  (log_ratioInfinity_analyticAt ξ η x).dslope 0

theorem logSlope_zero (ξ η x : ℝ) :
    logSlope ξ η x 0 = (Primitive.w ξ η x : ℂ) + (Primitive.w ξ η x : ℂ)⁻¹ := by
  rw [logSlope,dslope_same,(log_ratioInfinity_hasDerivAt ξ η x).deriv]

theorem logSlope_eq (ξ η x : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    logSlope ξ η x ζ = Complex.log (ratioInfinity ξ η x ζ)/ζ := by
  rw [logSlope,dslope_of_ne _ hζ,slope_def_field]
  simp only [ratioInfinity_zero,Complex.log_one,sub_zero]

theorem scaled_logSlope_zero (ξ η x : ℝ) (hη : 0 < η) :
    projectionScaled ξ η 0 * logSlope ξ η x 0 = -(Primitive.R ξ η x : ℂ) := by
  rw [logSlope_zero]
  have he : (Primitive.w ξ η x : ℂ)+(Primitive.w ξ η x : ℂ)⁻¹ =
      ((2*Primitive.R ξ η x/η : ℝ) : ℂ) := by exact_mod_cast Primitive.w_add_inv ξ η x hη
  rw [he]
  simp only [projectionScaled,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_sub,add_zero]
  push_cast
  field_simp [show (η : ℂ) ≠ 0 by exact_mod_cast hη.ne'] <;> ring

noncomputable def primitiveRemainderInfinity (ξ η : ℝ) (charges : List (ℝ × ℝ)) (ζ : ℂ) : ℂ :=
  (charges.map fun q => (q.2 : ℂ)*(projectionScaled ξ η ζ-(q.1 : ℂ)*ζ)*logSlope ξ η q.1 ζ).sum + Trace.constant ξ η charges

theorem primitiveRemainderInfinity_analyticAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    AnalyticAt ℂ (primitiveRemainderInfinity ξ η charges) 0 := by
  have hp : AnalyticAt ℂ (projectionScaled ξ η) 0 := by unfold projectionScaled; fun_prop
  have hs : AnalyticAt ℂ (fun ζ => (charges.map fun q => (q.2 : ℂ)*
      (projectionScaled ξ η ζ-(q.1 : ℂ)*ζ)*logSlope ξ η q.1 ζ).sum) 0 := by
    induction charges with
    | nil => exact analyticAt_const
    | cons q qs ih => exact ((analyticAt_const.mul (hp.sub (analyticAt_const.mul analyticAt_id))).mul (logSlope_analyticAt ξ η q.1)).add ih
  exact hs.add analyticAt_const

theorem primitiveRemainderInfinity_zero (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    primitiveRemainderInfinity ξ η charges 0 = Trace.constant ξ η charges - (Primitive.radicalMoment ξ η charges : ℂ) := by
  have hs : (charges.map fun q => (q.2 : ℂ)*(projectionScaled ξ η 0-(q.1 : ℂ)*0)*logSlope ξ η q.1 0).sum =
      -(Primitive.radicalMoment ξ η charges : ℂ) := by
    induction charges with
    | nil => simp [Primitive.radicalMoment]
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons,mul_zero,sub_zero] at *
      rw [ih,mul_assoc,scaled_logSlope_zero ξ η q.1 hη]
      simp only [Primitive.radicalMoment,List.map_cons,List.sum_cons]
      push_cast
      ring
  unfold primitiveRemainderInfinity
  rw [hs]
  ring

theorem primitiveRemainderInfinity_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {ζ : ℂ} (hζ : ζ ∈ upper) :
    primitiveRemainderInfinity ξ η charges ζ = Trace.potential ξ η charges (deck ζ) - (Real.pi : ℂ)*I*projection ξ η (deck ζ) := by
  have hn := upper_ne_zero hζ
  have hs : (charges.map fun q => (q.2 : ℂ)*(projectionScaled ξ η ζ-(q.1 : ℂ)*ζ)*logSlope ξ η q.1 ζ).sum =
      (charges.map fun q => (q.2 : ℂ)*(projection ξ η (deck ζ)-(q.1 : ℂ))*Complex.log (Trace.ratio ξ η q.1 (deck ζ))).sum := by
    congr 1
    apply List.map_congr_left
    intro q hq
    rw [projection_deck,projectionScaled_eq ξ η hn,logSlope_eq ξ η q.1 hn,ratioInfinity_eq ξ η q.1 hη hζ]
    field_simp <;> ring
  unfold primitiveRemainderInfinity Trace.potential
  rw [hs]
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.primitiveRemainderInfinity_zero
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.primitiveRemainderInfinity_eq
