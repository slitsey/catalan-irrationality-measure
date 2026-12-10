module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.NodeCalculus
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Mixed

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric
open scoped ContDiff

 theorem AlgebraicData.contDiff_Gy {P : Parameters} (d : AlgebraicData P) (n : ℕ∞ω) :
    ContDiff ℂ n (fun p : ℂ × ℂ => d.Gy p.1 p.2) := by
  have hf : (fun p : ℂ × ℂ => d.Gy p.1 p.2)=
      (fun p => fderiv ℂ (fun q : ℂ × ℂ => d.G q.1 q.2) p (1,0)) := by
    funext p
    have hh := bivariate_deriv_fst ((d.contDiff_G 1).differentiable (by norm_num) p)
    change deriv (fun u => d.G u p.2) p.1 = _ at hh
    rw [d.G_fst_deriv] at hh
    exact hh
  rw [hf]
  exact ((d.contDiff_G (n+1)).fderiv_right (le_refl (n+1))).clm_apply contDiff_const

 theorem AlgebraicData.contDiff_Gt {P : Parameters} (d : AlgebraicData P) (n : ℕ∞ω) :
    ContDiff ℂ n (fun p : ℂ × ℂ => d.Gt p.1 p.2) := by
  have hf : (fun p : ℂ × ℂ => d.Gt p.1 p.2)=
      (fun p => fderiv ℂ (fun q : ℂ × ℂ => d.G q.1 q.2) p (0,1)) := by
    funext p
    exact bivariate_deriv_snd ((d.contDiff_G 1).differentiable (by norm_num) p)
  rw [hf]
  exact ((d.contDiff_G (n+1)).fderiv_right (le_refl (n+1))).clm_apply contDiff_const

 theorem AlgebraicData.Gt_fst_deriv {P : Parameters} (d : AlgebraicData P) (r t : ℂ) :
    deriv (fun u => d.Gt u t) r=d.Gyt r t := by
  have hh := bivariate_mixed_deriv (d.contDiff_G 2) r t
  change deriv (fun u => deriv (fun v => d.G u v) t) r =
    deriv (fun v => deriv (fun u => d.G u v) r) t at hh
  have hf : (fun v => deriv (fun u => d.G u v) r)=(fun v => d.Gy r v) := by
    funext v
    exact d.G_fst_deriv r v
  rw [hf] at hh
  exact hh

 theorem AlgebraicData.Gy_chain {P : Parameters} (d : AlgebraicData P)
    {f : ℂ → ℂ} {v x : ℂ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun z => d.Gy (f z) z) (d.Gyy (f x) x*v+d.Gyt (f x) x) x := by
  have hd := hasDerivAt_bivariate ((d.contDiff_Gy 1).differentiable (by norm_num) (f x,x)) hf
  change HasDerivAt (fun z => d.Gy (f z) z)
    (deriv (fun u => d.Gy u x) (f x)*v+deriv (fun u => d.Gy (f x) u) x) x at hd
  rw [d.Gy_fst_deriv] at hd
  exact hd

 theorem AlgebraicData.Gt_chain {P : Parameters} (d : AlgebraicData P)
    {f : ℂ → ℂ} {v x : ℂ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun z => d.Gt (f z) z) (d.Gyt (f x) x*v+d.Gtt (f x) x) x := by
  have hd := hasDerivAt_bivariate ((d.contDiff_Gt 1).differentiable (by norm_num) (f x,x)) hf
  change HasDerivAt (fun z => d.Gt (f z) z)
    (deriv (fun u => d.Gt u x) (f x)*v+deriv (fun u => d.Gt (f x) u) x) x at hd
  rw [d.Gt_fst_deriv] at hd
  exact hd

#print axioms AlgebraicData.Gy_chain
#print axioms AlgebraicData.Gt_chain
end CatalanCore.Uniform.Root.G239.Curve
