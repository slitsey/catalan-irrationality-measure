module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.NodeDerivatives
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open scoped ContDiff

 theorem analytic_zero_of_upper {f : ℂ → ℂ} {x : ℝ} (hf : AnalyticAt ℂ f x)
    (hz : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → f z=0) :
    ∀ᶠ z : ℂ in 𝓝 (x : ℂ), f z=0 := by
  haveI := upperReal_neBot x
  apply hf.frequently_zero_iff_eventually_zero.mp
  have he : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), f z=0 := by
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hi
    exact hz hi
  have hle : 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) := by
    apply nhdsWithin_mono
    intro z hz
    change z ≠ (x : ℂ)
    intro hzx
    subst z
    have hh : 0 < (x : ℂ).im := hz
    simpa using hh
  exact he.frequently.filter_mono hle

 theorem SheetFields.germ_root {P : Parameters} {d : AlgebraicData P} {e : CatalanCore.Uniform.Decay.Machine.RH.Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) {x : ℝ} {k : Fin 4}
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F x)
    (hg : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 ≤ z.im → y k z=F z) :
    ∀ᶠ z : ℂ in 𝓝 (x : ℂ), d.G (F z) z=0 := by
  have hGa : AnalyticAt ℂ (fun z => d.G (F z) z) (x : ℂ) := by
    simpa only [Function.comp_def,id_eq] using (d.contDiff_G ω).contDiffAt.analyticAt.comp (hF.prod analyticAt_id)
  apply analytic_zero_of_upper hGa
  filter_upwards [hg] with z hz hi
  rw [← hz hi.le]
  exact hy.quartic k z hi

 theorem AlgebraicData.root_quadratic {P : Parameters} (d : AlgebraicData P)
    {F : ℂ → ℂ} {x : ℂ} (hF : AnalyticAt ℂ F x)
    (hGy : d.Gy (F x) x=0) (hroot : ∀ᶠ z : ℂ in 𝓝 x, d.G (F z) z=0) :
    d.Gyy (F x) x*(deriv F x)^2+2*d.Gyt (F x) x*deriv F x+d.Gtt (F x) x=0 := by
  have hrootEq : (fun z => d.G (F z) z) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := hroot
  have hDz := hrootEq.deriv
  have hT : (fun z => d.Gy (F z) z*deriv F z+d.Gt (F z) z) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [hF.eventually_analyticAt,hDz] with z hz hzero
    have hd := (d.G_chain hz.differentiableAt.hasDerivAt).deriv
    change deriv (fun u => d.G (F u) u) z=_ at hd
    rw [← hd,hzero]
    exact deriv_const z 0
  have hTd := ((d.Gy_chain hF.differentiableAt.hasDerivAt).mul
    hF.deriv.differentiableAt.hasDerivAt).add (d.Gt_chain hF.differentiableAt.hasDerivAt)
  change HasDerivAt (fun z => d.Gy (F z) z*deriv F z+d.Gt (F z) z) _ x at hTd
  have he := hTd.deriv.symm.trans hT.deriv_eq
  simp only [deriv_const,hGy,zero_mul,add_zero] at he
  calc
    d.Gyy (F x) x*(deriv F x)^2+2*d.Gyt (F x) x*deriv F x+d.Gtt (F x) x
        = (d.Gyy (F x) x*deriv F x+d.Gyt (F x) x)*deriv F x+
            (d.Gyt (F x) x*deriv F x+d.Gtt (F x) x) := by ring
    _ = 0 := he

#print axioms AlgebraicData.root_quadratic
end CatalanCore.Uniform.Root.G239.Curve
