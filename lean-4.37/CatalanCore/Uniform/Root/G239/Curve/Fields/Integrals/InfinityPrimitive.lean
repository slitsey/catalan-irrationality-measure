module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Reciprocal
public import CatalanCore.Uniform.Decay.Machine.Lowner.ConvexTransport
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Bornology Metric

 theorem primitive_limit_at_infinity {f g : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hf : ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℂ f z)
    (ht : Tendsto (fun z : ℂ => z*f z) (cobounded ℂ) (𝓝 a))
    (hg : ∀ z : ℂ, 0 < z.im → HasDerivAt g (f z) z) :
    ∃ L : ℂ, Tendsto (fun z => g z-a*log z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 L) := by
  obtain ⟨Q,hQ,heq⟩ := exterior_residue_removable hf ht
  have he : ∀ᶠ u : ℂ in 𝓝 (0 : ℂ), u ≠ 0 → Q u=-(u⁻¹)^2*(f u⁻¹-a*u) := by
    simpa only [nhdsWithin,eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using heq
  have hgood : ∀ᶠ u : ℂ in 𝓝 (0 : ℂ), DifferentiableAt ℂ Q u ∧
      (u ≠ 0 → Q u=-(u⁻¹)^2*(f u⁻¹-a*u)) := by
    filter_upwards [hQ.eventually_analyticAt,he] with u hu he'
    exact ⟨hu.differentiableAt,he'⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨A,hAl,hAd⟩ := CatalanCore.Uniform.Decay.Machine.Lowner.convex_primitive
    isOpen_ball (convex_ball (0 : ℂ) r) (fun u hu => (hball hu).1.differentiableWithinAt)
  let U : Set ℂ := ball 0 r ∩ {u : ℂ | u.im<0}
  let V : ℂ → ℂ := fun u => g u⁻¹-a*log u⁻¹-A u
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_im continuous_const)
  have hUc : IsPreconnected U := ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hVd (u : ℂ) (hu : u ∈ U) : HasDerivAt V 0 u := by
    have hui : u.im<0 := hu.2
    have hun : u ≠ 0 := by intro he; subst u; simpa using hui
    have hupi : 0 < u⁻¹.im := by
      rw [Complex.inv_im]
      exact div_pos (neg_pos.mpr hui) (Complex.normSq_pos.mpr hun)
    have hslit : u⁻¹ ∈ slitPlane := Or.inr (ne_of_gt hupi)
    have hd := (((hg u⁻¹ hupi).sub ((hasDerivAt_log hslit).const_mul a)).comp u
      (hasDerivAt_inv hun)).sub (hAd u hu.1)
    have hqq := (hball hu.1).2 hun
    have hzero : (f u⁻¹-a*(u⁻¹)⁻¹)*(-(u^2)⁻¹)-Q u=0 := by
      rw [hqq]
      simp only [inv_inv,inv_pow]
      ring
    change HasDerivAt (fun v => g v⁻¹-a*log v⁻¹-A v) _ u at hd
    rw [hzero] at hd
    exact hd
  obtain ⟨K,hK⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun u hu => (hVd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hVd u hu).deriv)
  have hit : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (0 : ℂ)) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have hAt : Tendsto (fun z : ℂ => A z⁻¹+K)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (A 0+K)) :=
    ((hAd 0 (by simpa using hr)).continuousAt.tendsto.comp hit).add_const K
  refine ⟨A 0+K,hAt.congr' ?_⟩
  have hup : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}), 0 < z.im := by
    rw [eventually_inf_principal]
    exact Filter.Eventually.of_forall (fun z hz => hz)
  filter_upwards [hit.eventually (Metric.ball_mem_nhds (0 : ℂ) hr),hup] with z hz hzi
  have hzn : z ≠ 0 := by intro he; subst z; simpa using hzi
  have hzi' : z⁻¹.im<0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hzi) (Complex.normSq_pos.mpr hzn)
  have hh := hK z⁻¹ ⟨hz,hzi'⟩
  change g (z⁻¹)⁻¹-a*log (z⁻¹)⁻¹-A z⁻¹=K at hh
  rw [inv_inv] at hh
  linear_combination -hh

#print axioms primitive_limit_at_infinity
end CatalanCore.Uniform.Root.G239.Curve
