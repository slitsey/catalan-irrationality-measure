module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointChart
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Geometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Boundary
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- Two holomorphic square roots on a connected open set agree if they agree once
at a point where the root is nonzero. -/
theorem roots_eq_on_connected {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hsq : ∀ z ∈ U, f z ^ 2 = g z ^ 2) {a : ℂ} (ha : a ∈ U) (hga : g a ≠ 0)
    (he : f a = g a) : U.EqOn f g := by
  have hn : f a + g a ≠ 0 := by rw [he, ← two_mul]; exact mul_ne_zero (by norm_num) hga
  have hev : ∀ᶠ z in 𝓝 a, f z + g z ≠ 0 :=
    ((hf a ha).continuousAt.add (hg a ha).continuousAt).eventually_ne hn
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hconn ha
  filter_upwards [hU.mem_nhds ha, hev] with z hz hne
  have hp : (f z - g z) * (f z + g z) = 0 := by linear_combination hsq z hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hne)

/-- At a regular real end the plus side is the raw branch selected by x>J. -/
theorem q_raw_near_endpoint (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (htan : (deriv L.γ 1).im < 0) :
    ∃ r > (0 : ℝ), ∀ τ ∈ ball (1 : ℂ) r ∩ upper,
      q L J (L.γ τ) = Complex.sqrt (L.γ τ - L.γ 0) := by
  have ha : 0 < (L.γ 0).im := by simpa only [ofReal_zero] using hup 0 ⟨le_rfl, zero_lt_one⟩
  obtain ⟨r, hr, hcontrol, τ0, hτ0, hτ0i, x, hx, hτ0x⟩ := endpoint_chart L hJ ha htan
  let U : Set ℂ := ball (1 : ℂ) r ∩ upper
  have hU : IsOpen U := Metric.isOpen_ball.inter upper_open
  have hc : IsPreconnected U := ((convex_ball _ _).inter upper_convex).isPreconnected
  have hγ {τ : ℂ} (hτ : τ ∈ U) : DifferentiableAt ℂ L.γ τ :=
    L.differentiableOn.differentiableAt (L.isOpen_W.mem_nhds (hcontrol τ hτ.1).1)
  have hf : AnalyticOnNhd ℂ (fun τ => q L J (L.γ τ)) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro τ hτ
    have hprops := hcontrol τ hτ.1
    have hlog := (arcLog_differentiableAt L (hprops.2.2 hτ.2).1).comp τ (hγ hτ)
    have hs := (Complex.differentiableAt_sqrt (hprops.2.2 hτ.2).2).comp τ ((hγ hτ).sub_const (J : ℂ))
    exact (hs.mul (hlog.neg.div_const (2 : ℂ)).cexp).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun τ => Complex.sqrt (L.γ τ - L.γ 0)) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro τ hτ
    exact ((Complex.differentiableAt_sqrt (hcontrol τ hτ.1).2.1).comp τ
      ((hγ hτ).sub_const (L.γ 0))).differentiableWithinAt
  have hsquare : ∀ τ ∈ U, q L J (L.γ τ)^2 = Complex.sqrt (L.γ τ - L.γ 0)^2 := by
    intro τ hτ
    rw [sqrt_square, q_square L hJ (((hcontrol τ hτ.1).2.2 hτ.2).1)]
  have hgne : Complex.sqrt (L.γ τ0 - L.γ 0) ≠ 0 := by
    intro he
    have hh := sqrt_square (L.γ τ0 - L.γ 0)
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact slitPlane_ne_zero (hcontrol τ0 hτ0).2.1 hh.symm
  have heq : q L J (L.γ τ0) = Complex.sqrt (L.γ τ0 - L.γ 0) := by
    rw [hτ0x]
    exact q_real_right L hJ hup hx
  exact ⟨r, hr, roots_eq_on_connected hU hc hf hg hsquare ⟨hτ0, hτ0i⟩ hgne heq⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.q_raw_near_endpoint
