module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open ContinuousLinearMap

 theorem bivariate_deriv_fst {H : ℂ × ℂ → ℂ} {r t : ℂ}
    (h : DifferentiableAt ℂ H (r,t)) :
    deriv (fun u => H (u,t)) r = fderiv ℂ H (r,t) (1,0) := by
  have hd := (h.hasFDerivAt.comp r (hasFDerivAt_prodMk_left r t)).hasDerivAt
  simpa [Function.comp_def] using hd.deriv

 theorem bivariate_deriv_snd {H : ℂ × ℂ → ℂ} {r t : ℂ}
    (h : DifferentiableAt ℂ H (r,t)) :
    deriv (fun u => H (r,u)) t = fderiv ℂ H (r,t) (0,1) := by
  have hd := (h.hasFDerivAt.comp t (hasFDerivAt_prodMk_right r t)).hasDerivAt
  simpa [Function.comp_def] using hd.deriv

 theorem hasDerivAt_bivariate {H : ℂ × ℂ → ℂ} {f : ℂ → ℂ} {v x : ℂ}
    (h : DifferentiableAt ℂ H (f x,x)) (hf : HasDerivAt f v x) :
    HasDerivAt (fun z => H (f z,z))
      (deriv (fun u => H (u,x)) (f x)*v+deriv (fun u => H (f x,u)) x) x := by
  have hc : HasDerivAt (fun z => H (f z,z)) (fderiv ℂ H (f x,x) (v,1)) x := by
    convert (HasFDerivAt.comp (g := H) (f := fun z : ℂ => (f z,z)) x h.hasFDerivAt
      (by simpa only [id_eq] using hf.hasFDerivAt.prodMk (hasFDerivAt_id x))).hasDerivAt using 1 <;> simp [Function.comp_def]
  have he : (v,(1 : ℂ)) = v • ((1 : ℂ),0)+((0 : ℂ),1) := by ext <;> simp
  have hl : fderiv ℂ H (f x,x) (v,1)=
      deriv (fun u => H (u,x)) (f x)*v+deriv (fun u => H (f x,u)) x := by
    rw [he,map_add,map_smul,← bivariate_deriv_fst h,← bivariate_deriv_snd h]
    simp only [smul_eq_mul]
    ring
  rw [hl] at hc
  exact hc

#print axioms hasDerivAt_bivariate
end CatalanCore.Uniform.Root.G239.Curve
