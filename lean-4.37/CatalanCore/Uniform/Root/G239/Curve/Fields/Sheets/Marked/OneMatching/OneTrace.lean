module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.ColumnSeed
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Multiplicity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FinitePairProfile
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryNoRealPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_one_right_profiles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (c : Fin 4 → ℂ)
    (hL : ∀ k, Tendsto (fun z : ℂ => (z-1)*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 (c k))) (k : Fin 4) :
    Tendsto (fun x : ℝ => (x-1)*(boundaryValue (r k) x).re)
      (𝓝[e.interval 6] 1) (𝓝 (c k).re) := by
  have hg (x : ℝ) (hx : x ∈ e.interval 6) : HasUpperGerm (r k) x :=
    exists_upper_boundary_germ h 6 hx (ne_of_gt (by linarith [hx.1] : 0 < x))
      (r k) (hra k) (hrq k)
  have ht := boundary_profile_limit (A := fun z : ℂ => z-1) (S := e.interval 6)
    (hL k) hg (fun _ _ => continuousAt_id.sub continuousAt_const)
  simpa only [Function.comp_def,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.one_re,Complex.sub_im,Complex.ofReal_im,Complex.one_im,sub_self,
    zero_mul,sub_zero] using Complex.continuous_re.continuousAt.tendsto.comp ht
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
