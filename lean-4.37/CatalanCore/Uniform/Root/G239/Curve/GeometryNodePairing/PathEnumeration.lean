module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.FiniteEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDegree
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyBox
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set CatalanMeasure.Parametric

theorem upper_roots_cover {P : Parameters} (d : AlgebraicData P) (a : Fin 4 → ℂ)
    (hi : Function.Injective a) {z : ℂ} (hz : 0<z.im)
    (hr : ∀ k, d.G (a k) z=0) {y : ℂ} (hy : d.G y z=0) : ∃ k, y=a k := by
  have hn (x : ℝ) : z≠(x : ℂ) := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hh
    linarith
  exact four_roots_cover (d.GPolynomial z)
    (d.GPolynomial_degree z (by simpa using hn 0) (by simpa using hn 1) (by simpa using hn (-1))) a hi hr y hy

theorem marked_path_identification {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {P : Parameters} (d : AlgebraicData P) (r : Fin 4 → ℂ → ℂ)
    (ha : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0<z.im})
    (hq : ∀ k z, 0<z.im → d.G (r k z) z=0)
    (hi : ∀ z, 0<z.im → z≠d.w → Function.Injective (fun k => r k z))
    (γ : T → ℂ) (hγ : Continuous γ) (hup : ∀ t, 0<(γ t).im) (hn : ∀ t, γ t≠d.w)
    (f : T → ℂ) (hf : Continuous f) (hroot : ∀ t, d.G (f t) (γ t)=0)
    (k : Fin 4) (t0 : T) (h0 : f t0=r k (γ t0)) : ∀ t, f t=r k (γ t) := by
  apply enumeration_eq_of_one_point (fun k t => r k (γ t)) f
    (fun k => continuous_iff_continuousAt.mpr (fun t =>
      (ha k (γ t) (hup t)).continuousAt.comp hγ.continuousAt)) hf
    (fun t => hi (γ t) (hup t) (hn t))
    (fun t => upper_roots_cover d _ (hi (γ t) (hup t) (hn t)) (hup t)
      (fun k => hq k (γ t) (hup t)) (hroot t)) k t0 h0

theorem family_w_re_negative (t : NodeParameter) : (familyData t).w.re<0 := by
  open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239 in
  have hh := familyCoordinate_bound t 4
  change |(familyData t).w.re-(unitCentre[6]!:ℝ)/(unitScale:ℝ)|≤boxRadius 4 at hh
  have hh' := (abs_le.mp hh).2
  norm_num [boxRadius,unitCentre,unitScale,familyDelta] at hh'
  linarith
#print axioms marked_path_identification
#print axioms family_w_re_negative
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
