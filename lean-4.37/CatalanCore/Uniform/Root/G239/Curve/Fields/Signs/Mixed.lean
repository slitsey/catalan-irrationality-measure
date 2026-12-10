module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Bivariate
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open ContinuousLinearMap
open scoped ContDiff

 theorem deriv_fderiv_apply_fst {H : ℂ × ℂ → ℂ} {r t : ℂ} (v : ℂ × ℂ)
    (h : DifferentiableAt ℂ (fderiv ℂ H) (r,t)) :
    deriv (fun u => fderiv ℂ H (u,t) v) r = fderiv ℂ (fderiv ℂ H) (r,t) (1,0) v := by
  have hc := HasFDerivAt.comp (g := fderiv ℂ H) (f := fun u : ℂ => (u,t)) r h.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) r t)
  have hd := (hc.clm_apply (hasFDerivAt_const v r)).hasDerivAt
  simpa [Function.comp_def] using hd.deriv

 theorem deriv_fderiv_apply_snd {H : ℂ × ℂ → ℂ} {r t : ℂ} (v : ℂ × ℂ)
    (h : DifferentiableAt ℂ (fderiv ℂ H) (r,t)) :
    deriv (fun u => fderiv ℂ H (r,u) v) t = fderiv ℂ (fderiv ℂ H) (r,t) (0,1) v := by
  have hc := HasFDerivAt.comp (g := fderiv ℂ H) (f := fun u : ℂ => (r,u)) t h.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) r t)
  have hd := (hc.clm_apply (hasFDerivAt_const v t)).hasDerivAt
  simpa [Function.comp_def] using hd.deriv

 theorem bivariate_mixed_deriv {H : ℂ × ℂ → ℂ} (h : ContDiff ℂ 2 H) (r t : ℂ) :
    deriv (fun u => deriv (fun v => H (u,v)) t) r =
      deriv (fun v => deriv (fun u => H (u,v)) r) t := by
  have hD : Differentiable ℂ H := h.differentiable (by norm_num)
  have hL : DifferentiableAt ℂ (fderiv ℂ H) (r,t) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (r,t)
  have h1 : (fun u => deriv (fun v => H (u,v)) t)=(fun u => fderiv ℂ H (u,t) (0,1)) := by
    funext u
    exact bivariate_deriv_snd (hD (u,t))
  have h2 : (fun v => deriv (fun u => H (u,v)) r)=(fun v => fderiv ℂ H (r,v) (1,0)) := by
    funext v
    exact bivariate_deriv_fst (hD (r,v))
  rw [h1,h2,deriv_fderiv_apply_fst _ hL,deriv_fderiv_apply_snd _ hL]
  exact (h.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,1)

#print axioms bivariate_mixed_deriv
end CatalanCore.Uniform.Root.G239.Curve
