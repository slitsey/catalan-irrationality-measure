module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.ColumnBands
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.NodeRoot
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Reality
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_col_band_node {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : 0 < (y 3 d.ca).im := by
  have hca : d.ca ∈ e.interval 4 := h.ca_between
  have hs0 : 0 < e.s₁ := e.order.2.2.2.1
  have hca0 : d.ca ≠ 0 := by intro h0; linarith [h.ca_between.1]
  have hnon := quartic_col_band_nonnegative h hy he d.ca hca
  by_contra hn
  have him : (y 3 d.ca).im=0 := le_antisymm (not_lt.mp hn) hnon
  have hyreal : y 3 d.ca=((y 3 d.ca).re : ℂ) := by apply Complex.ext <;> simp [him]
  have hcollision : y 3 d.ca=y 2 d.ca := by
    have hh := (hy.y_real 4 d.ca hca hca0 3).2
    have hcj : (starRingEnd ℂ) (y 3 d.ca)=y 3 d.ca := by apply Complex.ext <;> simp [him]
    rw [hcj] at hh
    simpa [Ends.sheet,Equiv.swap_apply_def] using hh
  have hGy : d.Gy (y 3 d.ca) d.ca=0 := by
    by_contra hne
    exact SheetFields.simple_trace_ne h hy 4 hca hca0 (by decide : (3 : Fin 4) ≠ 2) hne hcollision
  have hroot := hy.quartic_real 4 hca hca0 3
  have hra : (y 3 d.ca).re=d.ya := h.unique_real_node (y 3 d.ca).re
    (by rw [← hyreal]; exact hroot) (by rw [← hyreal]; exact hGy)
  have hyval : y 3 d.ca=(d.ya : ℂ) := by rw [hyreal,hra]
  obtain ⟨F,hF,hFg⟩ := (hy.y_real 4 d.ca hca hca0 3).1
  have hFx : F d.ca=y 3 d.ca := ((mem_of_mem_nhds hFg) (by simp)).symm
  have hFval : F d.ca=(d.ya : ℂ) := hFx.trans hyval
  have hmin : IsLocalMin (fun t : ℝ => (F t).im) d.ca := by
    change ∀ᶠ t : ℝ in 𝓝 d.ca, (F d.ca).im ≤ (F t).im
    have hI : ∀ᶠ t : ℝ in 𝓝 d.ca, t ∈ Ioo e.s₁ e.s₂ := isOpen_Ioo.mem_nhds h.ca_between
    filter_upwards [hI,(Complex.continuous_ofReal.tendsto d.ca).eventually hFg] with t ht hFt
    rw [hFx,him,← hFt (by simp)]
    exact quartic_col_band_nonnegative h hy he t ht
  have hdim : HasDerivAt (fun t : ℝ => (F t).im) (deriv F (d.ca : ℂ)).im d.ca := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt d.ca
      hF.differentiableAt.hasDerivAt.comp_ofReal
  have hvim : (deriv F (d.ca : ℂ)).im=0 := hmin.hasDerivAt_eq_zero hdim
  have hquad := d.root_quadratic hF (by rw [hFx]; exact hGy) (hy.germ_root hF hFg)
  rw [hFval] at hquad
  have hrealquad := congrArg Complex.re hquad
  have hAi := d.Gyy_im_zero d.ya d.ca
  have hBi := d.Gyt_im_zero d.ya d.ca
  have hCi := d.Gtt_im_zero d.ya d.ca
  simp only [Complex.add_re,Complex.mul_re,pow_two,Complex.zero_re,
    hAi,hBi,hCi,hvim,zero_mul,mul_zero,sub_zero] at hrealquad
  norm_num at hrealquad
  have hdet := h.real_ordinary.2
  simp only [Complex.sub_re,Complex.mul_re,pow_two,
    hAi,hBi,hCi,zero_mul,mul_zero,sub_zero] at hdet
  have hmul : (d.Gyy d.ya d.ca).re*
      ((d.Gyy d.ya d.ca).re*(deriv F (d.ca : ℂ)).re^2+
        2*(d.Gyt d.ya d.ca).re*(deriv F (d.ca : ℂ)).re+(d.Gtt d.ya d.ca).re)=0 := by
    have hqr : (d.Gyy d.ya d.ca).re*(deriv F (d.ca : ℂ)).re^2+
        2*(d.Gyt d.ya d.ca).re*(deriv F (d.ca : ℂ)).re+(d.Gtt d.ya d.ca).re=0 := by
      nlinarith [hrealquad]
    rw [hqr,mul_zero]
  nlinarith [sq_nonneg ((d.Gyy d.ya d.ca).re*(deriv F (d.ca : ℂ)).re+(d.Gyt d.ya d.ca).re)]

 theorem quartic_col_band {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x ∈ e.interval 4, 0 < (y 3 x).im := by
  intro x hx
  by_cases heq : x=d.ca
  · subst x; exact quartic_col_band_node h hy he
  · exact quartic_col_band_off_node h hy he x hx heq

#print axioms quartic_col_band
end CatalanCore.Uniform.Root.G239.Curve
