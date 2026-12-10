module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.LocalForm

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex

 theorem square_chart_pullback {p : ℂ → Prop} {e : ℝ}
    (hp : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im → p z) :
    ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), 0 < w.re → 0 < w.im → p ((e : ℂ)+w^2) := by
  have ht : Tendsto (fun w : ℂ => (e : ℂ)+w^2) (𝓝 (0 : ℂ)) (𝓝 (e : ℂ)) := by
    have hc : Continuous (fun w : ℂ => (e : ℂ)+w^2) := by fun_prop
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using hc.tendsto 0
  filter_upwards [ht.eventually hp] with w hw hre him
  have hPu : 0 ≤ ((e : ℂ)+w^2).im := by
    simp only [add_im,ofReal_im,pow_two,mul_im,zero_add]
    nlinarith [mul_pos hre him]
  have hPn : (e : ℂ)+w^2 ≠ (e : ℂ) := by
    intro he
    have hs : w^2=0 := by linear_combination he
    have hw0 : w=0 := sq_eq_zero_iff.mp hs
    subst w; simpa using hre
  exact hw hPn hPu

 theorem HasSquareChart.congr {f g : ℂ → ℂ} {e : ℝ} (hf : HasSquareChart f e)
    (heq : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im → f z=g z) :
    HasSquareChart g e := by
  obtain ⟨Q,hQ,he⟩ := hf
  refine ⟨Q,hQ,?_⟩
  filter_upwards [he,square_chart_pullback heq] with w hw hh hre him
  rw [← hh hre him]
  exact hw hre him

#print axioms HasSquareChart.congr
end CatalanCore.Uniform.Root.G239.Curve
