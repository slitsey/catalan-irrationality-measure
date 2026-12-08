module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Trace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem phase_derivative_algebra {F π n y t π₁ n₁ y₁ : ℂ}
    (hF : F ≠ 0) (hπ : π ≠ 0)
    (ha : F*π = n+y) (hb : F*(t*π+π₁) = n₁+y₁)
    (hc : y*y₁ = n*n₁-π*π₁) (hd : y^2 = n^2-π^2) :
    π*y*t = π*n₁-n*π₁ := by
  have hh : F*π*(π*y*t-π*n₁+n*π₁) = 0 := by
    linear_combination π*y*hb + π*hc + (π₁*(n-y)-π*n₁)*ha - π₁*hd
  have he := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hF hπ)
  linear_combination he

/-- Differentiating the exponential and characteristic identities gives the
logarithmic differential without choosing any logarithm formula. -/
theorem phase_differential {θ π n y : ℂ → ℂ} {w t π₁ n₁ y₁ : ℂ}
    (hθ : HasDerivAt θ t w) (hπ : HasDerivAt π π₁ w)
    (hn : HasDerivAt n n₁ w) (hy : HasDerivAt y y₁ w)
    (hπ₀ : π w ≠ 0)
    (hexp : (fun z => Complex.exp (θ z)*π z) =ᶠ[𝓝 w] (fun z => n z+y z))
    (hsq : (fun z => y z^2) =ᶠ[𝓝 w] (fun z => n z^2-π z^2)) :
    π w*y w*t = π w*n₁-n w*π₁ := by
  have ha := hexp.eq_of_nhds
  have hb := (hθ.cexp.mul hπ).unique ((hn.add hy).congr_of_eventuallyEq hexp)
  have hc := (hy.pow 2).unique (((hn.pow 2).sub (hπ.pow 2)).congr_of_eventuallyEq hsq)
  have hB : Complex.exp (θ w)*(t*π w+π₁) = n₁+y₁ := by linear_combination hb
  have hC : y w*y₁ = n w*n₁-π w*π₁ := by linear_combination hc/2
  exact phase_derivative_algebra (Complex.exp_ne_zero _) hπ₀ ha hB hC hsq.eq_of_nhds

/-- After replacing Pi squared by E, stationary phase points satisfy the
polynomial numerator certificate used by the finite density checks. -/
theorem phase_differential_numerator {θ π n y E : ℂ → ℂ} {w t π₁ n₁ y₁ E₁ : ℂ}
    (hθ : HasDerivAt θ t w) (hπ : HasDerivAt π π₁ w)
    (hn : HasDerivAt n n₁ w) (hy : HasDerivAt y y₁ w) (hE : HasDerivAt E E₁ w)
    (hπ₀ : π w ≠ 0)
    (hexp : (fun z => Complex.exp (θ z)*π z) =ᶠ[𝓝 w] (fun z => n z+y z))
    (hsq : (fun z => y z^2) =ᶠ[𝓝 w] (fun z => n z^2-π z^2))
    (hπsq : (fun z => π z^2) =ᶠ[𝓝 w] E) :
    2*E w*y w*t = 2*E w*n₁-n w*E₁ := by
  have hh := phase_differential hθ hπ hn hy hπ₀ hexp hsq
  have he := (hπ.pow 2).unique (hE.congr_of_eventuallyEq hπsq)
  have hev := hπsq.eq_of_nhds
  linear_combination 2*π w*hh - n w*he - 2*(y w*t-n₁)*hev

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
