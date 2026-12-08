module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.PolePrimitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Ratio

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

/-- The charge ratio at infinity, expressed in the deck coordinate ζ=-1/w. -/
noncomputable def ratioInfinity (ξ η x : ℝ) (ζ : ℂ) : ℂ :=
  (1 + (Primitive.w ξ η x : ℂ)*ζ) / (1 - (Primitive.w ξ η x : ℂ)⁻¹*ζ)

@[simp] theorem ratioInfinity_zero (ξ η x : ℝ) : ratioInfinity ξ η x 0 = 1 := by simp [ratioInfinity]

theorem ratioInfinity_analyticAt (ξ η x : ℝ) : AnalyticAt ℂ (ratioInfinity ξ η x) 0 := by
  apply (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  simp

theorem log_ratioInfinity_analyticAt (ξ η x : ℝ) :
    AnalyticAt ℂ (fun ζ => Complex.log (ratioInfinity ξ η x ζ)) 0 := by
  apply (ratioInfinity_analyticAt ξ η x).clog
  simp [Complex.mem_slitPlane_iff]

theorem ratioInfinity_eq (ξ η x : ℝ) (hη : 0 < η) {ζ : ℂ} (hζ : ζ ∈ upper) :
    Trace.ratio ξ η x (deck ζ) = ratioInfinity ξ η x ζ := by
  let a := (Primitive.w ξ η x : ℂ)
  have ha : a ≠ 0 := by exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  have hζ0 := upper_ne_zero hζ
  have hd := Trace.ratio_den_ne_zero ξ η x (deck_mem_upper hζ)
  have hd' : 1 - a⁻¹*ζ ≠ 0 := by
    intro hh
    have hza : ζ = a := by
      have hh' := sub_eq_zero.mp hh
      field_simp [ha] at hh'
      exact hh'.symm
    have hi : ζ.im = 0 := by simpa only [a, Complex.ofReal_im] using congrArg Complex.im hza
    change 0 < ζ.im at hζ
    linarith
  change (-ζ⁻¹-a)/(-ζ⁻¹+a⁻¹) = (1+a*ζ)/(1-a⁻¹*ζ)
  change -ζ⁻¹ + a⁻¹ ≠ 0 at hd
  apply (div_eq_div_iff hd hd').mpr
  field_simp [hζ0, ha]
  <;> ring

/-- Multiplying the physical projection by the reciprocal coordinate removes its simple pole. -/
noncomputable def projectionScaled (ξ η : ℝ) (ζ : ℂ) : ℂ :=
  (ξ : ℂ)*ζ + ((η/2 : ℝ) : ℂ)*(ζ^2-1)

theorem projectionScaled_eq (ξ η : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    projectionScaled ξ η ζ = ζ * projection ξ η ζ := by
  unfold projectionScaled projection
  field_simp
  <;> ring

/-- The explicit charge primitive after removal of its infinity pole. -/
noncomputable def infinityNumerator (ξ η : ℝ) (charges : List (ℝ × ℝ)) (ζ : ℂ) : ℂ :=
  (Real.pi : ℂ)*I*projectionScaled ξ η ζ +
    (charges.map fun q => (q.2 : ℂ)*(projectionScaled ξ η ζ-(q.1 : ℂ)*ζ)*
      Complex.log (ratioInfinity ξ η q.1 ζ)).sum + Trace.constant ξ η charges * ζ

theorem infinityNumerator_analyticAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    AnalyticAt ℂ (infinityNumerator ξ η charges) 0 := by
  have hz : AnalyticAt ℂ (projectionScaled ξ η) 0 := by unfold projectionScaled; fun_prop
  have hs : AnalyticAt ℂ (fun ζ => (charges.map fun q => (q.2 : ℂ)*
      (projectionScaled ξ η ζ-(q.1 : ℂ)*ζ)*Complex.log (ratioInfinity ξ η q.1 ζ)).sum) 0 := by
    induction charges with
    | nil => simp only [List.map_nil, List.sum_nil]; exact analyticAt_const
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((analyticAt_const.mul (hz.sub (analyticAt_const.mul analyticAt_id))).mul
        (log_ratioInfinity_analyticAt ξ η q.1)).add ih
  unfold infinityNumerator
  simpa only [Pi.add_def, Pi.mul_def, id_eq] using ((analyticAt_const.mul hz).add hs).add (analyticAt_const.mul analyticAt_id)

@[simp] theorem infinityNumerator_zero (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    infinityNumerator ξ η charges 0 = -(Real.pi : ℂ)*I*((η/2 : ℝ) : ℂ) := by
  simp [infinityNumerator, projectionScaled]

theorem infinityNumerator_zero_ne (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    infinityNumerator ξ η charges 0 ≠ 0 := by
  rw [infinityNumerator_zero]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ne_of_gt Real.pi_pos)) Complex.I_ne_zero)
    (by exact_mod_cast ne_of_gt (half_pos hη))

/-- The actual charge potential has this analytic simple-pole numerator at infinity. -/
theorem infinityNumerator_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {ζ : ℂ} (hζ : ζ ∈ upper) :
    infinityNumerator ξ η charges ζ = ζ * Trace.potential ξ η charges (deck ζ) := by
  have hζ0 := upper_ne_zero hζ
  have hs : (charges.map fun q => (q.2 : ℂ)*(projectionScaled ξ η ζ-(q.1 : ℂ)*ζ)*
      Complex.log (ratioInfinity ξ η q.1 ζ)).sum =
      ζ * (charges.map fun q => (q.2 : ℂ)*(projection ξ η ζ-(q.1 : ℂ))*
        Complex.log (Trace.ratio ξ η q.1 (deck ζ))).sum := by
    induction charges with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      rw [projectionScaled_eq ξ η hζ0, ratioInfinity_eq ξ η q.1 hη hζ]
      ring
  unfold infinityNumerator Trace.potential
  rw [hs, projectionScaled_eq ξ η hζ0, projection_deck]
  ring

theorem trace_infinity_pole (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {ζ : ℂ} (hζ : ζ ∈ upper) :
    Trace.potential ξ η charges (deck ζ) = infinityNumerator ξ η charges ζ / ζ := by
  apply (eq_div_iff (upper_ne_zero hζ)).mpr
  rw [infinityNumerator_eq ξ η charges hη hζ, mul_comm]

#print axioms trace_infinity_pole
#print axioms ratioInfinity_eq
#print axioms infinityNumerator_analyticAt

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux



