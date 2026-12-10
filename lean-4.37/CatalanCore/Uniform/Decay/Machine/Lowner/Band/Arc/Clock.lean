module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set

/-- Cubic at the tip; quadratic at a nonzero-phase end and cubic at a zero-phase end. -/
def shape (cubicEnd : Bool) (σ : ℝ) : ℝ :=
  if cubicEnd then 10*σ^3-15*σ^4+6*σ^5 else 4*σ^3-3*σ^4
noncomputable def clock (cubicEnd : Bool) (T σ : ℝ) : ℝ := T*shape cubicEnd σ
noncomputable def shapeC (cubicEnd : Bool) (σ : ℂ) : ℂ :=
  if cubicEnd then 10*σ^3-15*σ^4+6*σ^5 else 4*σ^3-3*σ^4
def endOrder (cubicEnd : Bool) : ℕ := if cubicEnd then 3 else 2
noncomputable def tipFactor (cubicEnd : Bool) (σ : ℂ) : ℂ :=
  if cubicEnd then 10-15*σ+6*σ^2 else 4-3*σ
noncomputable def endFactor (cubicEnd : Bool) (σ : ℂ) : ℂ :=
  if cubicEnd then 1+3*σ+6*σ^2 else 1+2*σ+3*σ^2
noncomputable def clockDensity (cubicEnd : Bool) (T σ : ℝ) : ℝ :=
  if cubicEnd then 30*T*σ^2*(1-σ)^2 else 12*T*σ^2*(1-σ)

 theorem clock_zero (b : Bool) (T : ℝ) : clock b T 0=0 := by cases b <;> simp [clock,shape]
 theorem clock_one (b : Bool) (T : ℝ) : clock b T 1=T := by cases b <;> norm_num [clock,shape]
 theorem shapeC_real (b : Bool) (σ : ℝ) : shapeC b (σ:ℂ)=(shape b σ:ℂ) := by
  cases b <;> simp [shape,shapeC]
 theorem shapeC_tip (b : Bool) (σ : ℂ) : shapeC b σ=σ^3*tipFactor b σ := by
  cases b <;> dsimp [shapeC,tipFactor] <;> ring
 theorem shapeC_end (b : Bool) (σ : ℂ) :
    1-shapeC b σ=(1-σ)^(endOrder b)*endFactor b σ := by
  cases b <;> dsimp [shapeC,endOrder,endFactor] <;> ring
 theorem tipFactor_zero_ne (b : Bool) : tipFactor b 0 ≠ 0 := by cases b <;> norm_num [tipFactor]
 theorem endFactor_one_ne (b : Bool) : endFactor b 1 ≠ 0 := by cases b <;> norm_num [endFactor]
 theorem endOrder_ne_zero (b : Bool) : endOrder b ≠ 0 := by cases b <;> norm_num [endOrder]
 theorem tipFactor_analytic (b : Bool) : AnalyticAt ℂ (tipFactor b) 0 := by
  cases b
  · change AnalyticAt ℂ (fun σ : ℂ => 4-3*σ) 0; fun_prop
  · change AnalyticAt ℂ (fun σ : ℂ => 10-15*σ+6*σ^2) 0; fun_prop
 theorem endFactor_analytic (b : Bool) : AnalyticAt ℂ (endFactor b) 1 := by
  cases b
  · change AnalyticAt ℂ (fun σ : ℂ => 1+2*σ+3*σ^2) 1; fun_prop
  · change AnalyticAt ℂ (fun σ : ℂ => 1+3*σ+6*σ^2) 1; fun_prop

 theorem clock_hasDerivAt (b : Bool) (T σ : ℝ) :
    HasDerivAt (clock b T) (clockDensity b T σ) σ := by
  have h3 := (hasDerivAt_id σ).pow 3
  have h4 := (hasDerivAt_id σ).pow 4
  have h5 := (hasDerivAt_id σ).pow 5
  cases b
  · convert ((h3.const_mul 4).fun_sub (h4.const_mul 3)).const_mul T using 1 <;>
      first | rfl | (funext y; dsimp [clock,shape] <;> ring) | (simp [clockDensity,id_eq] <;> ring)
  · convert (((h3.const_mul 10).fun_sub (h4.const_mul 15)).fun_add (h5.const_mul 6)).const_mul T using 1 <;>
      first | rfl | (funext y; dsimp [clock,shape] <;> ring) | (simp [clockDensity,id_eq] <;> ring)

 theorem clockDensity_nonnegative (b : Bool) {T σ : ℝ} (hT : 0<T) (hσ : σ ∈ Icc (0:ℝ) 1) :
    0≤clockDensity b T σ := by
  cases b <;> dsimp [clockDensity]
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT.le) (sq_nonneg _)) (sub_nonneg.mpr hσ.2)
  · positivity
 theorem clockDensity_positive (b : Bool) {T σ : ℝ} (hT : 0<T) (hσ : σ ∈ Ioo (0:ℝ) 1) :
    0<clockDensity b T σ := by
  have hσ0 : 0<σ := hσ.1
  have h1 : 0<1-σ := sub_pos.mpr hσ.2
  cases b <;> dsimp [clockDensity] <;> positivity

 theorem clock_strictMono (b : Bool) {T : ℝ} (hT : 0<T) :
    StrictMonoOn (clock b T) (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun σ _ => (clock_hasDerivAt b T σ).continuousAt.continuousWithinAt
  · intro σ hσ
    rw [(clock_hasDerivAt b T σ).deriv]
    exact clockDensity_positive b hT (by simpa only [interior_Icc] using hσ)

 theorem clock_mem_Ioo (b : Bool) {T σ : ℝ} (hT : 0<T) (hσ : σ ∈ Ioo (0:ℝ) 1) :
    clock b T σ ∈ Ioo (0:ℝ) T := by
  have hl := clock_strictMono b hT (show (0:ℝ) ∈ Icc 0 1 by norm_num) (Ioo_subset_Icc_self hσ) hσ.1
  have hr := clock_strictMono b hT (Ioo_subset_Icc_self hσ) (show (1:ℝ) ∈ Icc 0 1 by norm_num) hσ.2
  constructor
  · simpa only [clock_zero] using hl
  · simpa only [clock_one] using hr

#print axioms clock_strictMono
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc


