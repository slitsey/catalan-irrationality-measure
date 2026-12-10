module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Infinity
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def phaseInfinity (ξ η : ℝ) (charges : List (ℝ × ℝ)) (ζ : ℂ) : ℂ :=
  (charges.map fun q => (q.2 : ℂ)*Complex.log (ratioInfinity ξ η q.1 ζ)).sum

theorem log_ratioInfinity_hasDerivAt (ξ η x : ℝ) :
    HasDerivAt (fun ζ => Complex.log (ratioInfinity ξ η x ζ))
      ((Primitive.w ξ η x : ℂ) + (Primitive.w ξ η x : ℂ)⁻¹) 0 := by
  let a : ℂ := (Primitive.w ξ η x : ℂ)
  have hn : HasDerivAt (fun ζ : ℂ => 1+a*ζ) a 0 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0 : ℂ)).const_mul a).const_add 1
  have hd : HasDerivAt (fun ζ : ℂ => 1-a⁻¹*ζ) (-a⁻¹) 0 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0 : ℂ)).const_mul a⁻¹).const_sub 1
  have hr : HasDerivAt (ratioInfinity ξ η x) (a+a⁻¹) 0 := by
    convert! hn.div hd (by simp : (1-a⁻¹*(0 : ℂ)) ≠ 0) using 1 <;> simp [ratioInfinity,a]
  have hh := hr.clog (by simp [ratioInfinity,mem_slitPlane_iff])
  simpa only [ratioInfinity_zero,div_one] using hh

theorem phaseInfinity_analyticAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    AnalyticAt ℂ (phaseInfinity ξ η charges) 0 := by
  induction charges with
  | nil => exact analyticAt_const
  | cons q qs ih =>
    exact (analyticAt_const.mul (log_ratioInfinity_analyticAt ξ η q.1)).add ih

@[simp] theorem phaseInfinity_zero (ξ η : ℝ) (charges : List (ℝ × ℝ)) : phaseInfinity ξ η charges 0 = 0 := by
  simp [phaseInfinity]

theorem phaseInfinity_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    HasDerivAt (phaseInfinity ξ η charges) (((2*Primitive.radicalMoment ξ η charges/η : ℝ) : ℂ)) 0 := by
  induction charges with
  | nil =>
    change HasDerivAt (fun _ : ℂ => 0) (((2*0/η : ℝ) : ℂ)) 0
    convert! hasDerivAt_const (0 : ℂ) (0 : ℂ) using 1 <;> simp
  | cons q qs ih =>
    have he : (Primitive.w ξ η q.1 : ℂ) + (Primitive.w ξ η q.1 : ℂ)⁻¹ =
        ((2*Primitive.R ξ η q.1/η : ℝ) : ℂ) := by exact_mod_cast Primitive.w_add_inv ξ η q.1 hη
    have hh := ((log_ratioInfinity_hasDerivAt ξ η q.1).const_mul (q.2 : ℂ)).add ih
    convert! hh using 1
    rw [he]
    simp only [Primitive.radicalMoment,List.map_cons,List.sum_cons]
    push_cast
    ring

theorem phaseInfinity_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) {ζ : ℂ} (hζ : ζ ∈ upper) :
    phaseInfinity ξ η charges ζ = Trace.phase ξ η charges (deck ζ) - (Real.pi : ℂ)*I := by
  unfold phaseInfinity Trace.phase
  simp only [add_sub_cancel_left]
  congr 1
  apply List.map_congr_left
  intro q hq
  rw [ratioInfinity_eq ξ η q.1 hη hζ]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.phaseInfinity_hasDerivAt
