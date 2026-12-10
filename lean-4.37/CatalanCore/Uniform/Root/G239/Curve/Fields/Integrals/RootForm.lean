module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.HalfForm
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex
open CatalanCore.Uniform.Decay.Machine.RH

 theorem analytic_sqUpper_real {e : ℝ} (hm : e ≠ -1) (hp : e ≠ 1) :
    AnalyticAt ℂ Beta.sqUpper (e : ℂ) := by
  apply Beta.analyticAt_sqUpper
  · apply mem_slitPlane_iff.mpr
    right
    have hh : -(e-1) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hp)
    simpa [Complex.mul_im] using hh
  · apply mem_slitPlane_iff.mpr
    right
    have hh : e+1 ≠ 0 := by intro he; apply hm; linarith
    simpa [Complex.mul_im] using neg_ne_zero.mpr hh

 theorem inverse_root_square_chart_regular (a : ℂ) {e : ℝ} (hm : e ≠ -1) (hp : e ≠ 1) :
    HasSquareChart (fun z => a/Beta.sq z) e := by
  have hmc : (e : ℂ) ≠ -1 := by exact_mod_cast hm
  have hpc : (e : ℂ) ≠ 1 := by exact_mod_cast hp
  have hA : AnalyticAt ℂ (fun z : ℂ => a/Beta.sqUpper z) (e : ℂ) :=
    analyticAt_const.div (analytic_sqUpper_real hm hp) (Beta.sqUpper_ne_zero hmc hpc)
  apply square_chart_of_germ hA
  apply Filter.Eventually.of_forall
  intro z hn hi
  rw [Beta.sqUpper_eq_sq hi]

 theorem inverse_root_square_chart_end (a : ℂ) {e : ℝ} (he : e=1 ∨ e=-1) :
    HasSquareChart (fun z => a/Beta.sq z) e := by
  let S : ℂ → ℂ := fun z => upperCpow (1/2) (z+e)
  let P : ℂ → ℂ := fun w => (e : ℂ)+w^2
  have h2e : e+e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hS : AnalyticAt ℂ S (e : ℂ) := by
    have hb := analyticAt_upperCpow (x := e+e) h2e (1/2 : ℂ)
    have hb' : AnalyticAt ℂ (upperCpow (1/2)) ((e : ℂ)+(e : ℂ)) := by simpa only [ofReal_add] using hb
    have hi : AnalyticAt ℂ (fun z : ℂ => z+(e : ℂ)) (e : ℂ) := by fun_prop
    simpa only [S,Function.comp_def] using hb'.comp (f := fun z : ℂ => z+(e : ℂ)) hi
  have hS0 : S e ≠ 0 := by
    intro hz
    have hh := upperCpow_half_sq ((e : ℂ)+(e : ℂ))
    change upperCpow (1/2) ((e : ℂ)+(e : ℂ))=0 at hz
    rw [hz,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    have hc : (e : ℂ)+(e : ℂ) ≠ 0 := by exact_mod_cast h2e
    exact hc hh.symm
  have hP : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_id.pow 2)
  have hP0 : P 0=(e : ℂ) := by simp [P]
  have hSc : AnalyticAt ℂ (fun w => S (P w)) 0 := by
    simpa only [Function.comp_def] using hS.comp_of_eq hP hP0
  have hQ : AnalyticAt ℂ (fun w => 2*a/S (P w)) 0 :=
    analyticAt_const.div hSc (by rw [hP0]; exact hS0)
  refine ⟨fun w => 2*a/S (P w),hQ,?_⟩
  apply Filter.Eventually.of_forall
  intro w hre him
  have hwn : w ≠ 0 := by intro hz; subst w; simpa using hre
  have hPu : 0 < (P w).im := by
    dsimp [P]
    simp only [add_im,ofReal_im,pow_two,mul_im,zero_add]
    nlinarith [mul_pos hre him]
  have hsing : upperCpow (1/2) (P w-e)=w := by
    have hh : P w-e=w^2 := by dsimp [P]; ring
    rw [hh,upperCpow_eq (by
      simp only [pow_two,mul_im]
      nlinarith [mul_pos hre him])]
    simpa only [one_div] using Complex.sq_cpow_two_inv hre
  have hroot : Beta.sq (P w)=w*S (P w) := by
    rw [← Beta.sqUpper_eq_sq hPu.le,Beta.sqUpper]
    rcases he with rfl | rfl
    · simp only [Complex.ofReal_one] at hsing
      rw [hsing]
      simp only [S,Complex.ofReal_one]
    · have hs' : upperCpow (1/2) (P w+1)=w := by
        convert hsing using 1 <;> norm_num
      have hS' : upperCpow (1/2) (P w-1)=S (P w) := by
        simp only [S,Complex.ofReal_neg,Complex.ofReal_one,sub_eq_add_neg]
      rw [hs',hS']
      ring
  change 2*w*(a/Beta.sq (P w))=2*a/S (P w)
  rw [hroot]
  field_simp
  <;> ring

 theorem inverse_root_square_chart (a : ℂ) (e : ℝ) : HasSquareChart (fun z => a/Beta.sq z) e := by
  by_cases hp : e=1
  · exact inverse_root_square_chart_end a (Or.inl hp)
  by_cases hm : e=-1
  · exact inverse_root_square_chart_end a (Or.inr hm)
  exact inverse_root_square_chart_regular a hm hp

#print axioms inverse_root_square_chart
end CatalanCore.Uniform.Root.G239.Curve
