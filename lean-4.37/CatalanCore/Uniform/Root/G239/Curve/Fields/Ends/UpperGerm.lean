module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Reflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set

def UpperGerm (f : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → f z = F z

theorem UpperGerm.add {f g : ℂ → ℂ} {x : ℝ} (hf : UpperGerm f x) (hg : UpperGerm g x) :
    UpperGerm (fun z => f z + g z) x := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun z => F z + G z, hF.fun_add hG, ?_⟩
  filter_upwards [he,hg] with z hfz hgz him
  rw [hfz him,hgz him]

theorem UpperGerm.sub {f g : ℂ → ℂ} {x : ℝ} (hf : UpperGerm f x) (hg : UpperGerm g x) :
    UpperGerm (fun z => f z - g z) x := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun z => F z - G z, hF.fun_sub hG, ?_⟩
  filter_upwards [he,hg] with z hfz hgz him
  rw [hfz him,hgz him]

theorem UpperGerm.mul {f g : ℂ → ℂ} {x : ℝ} (hf : UpperGerm f x) (hg : UpperGerm g x) :
    UpperGerm (fun z => f z * g z) x := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun z => F z * G z, hF.fun_mul hG, ?_⟩
  filter_upwards [he,hg] with z hfz hgz him
  rw [hfz him,hgz him]

theorem UpperGerm.div_const {f : ℂ → ℂ} {x : ℝ} (hf : UpperGerm f x) (c : ℂ) :
    UpperGerm (fun z => f z / c) x := by
  obtain ⟨F,hF,he⟩ := hf
  refine ⟨fun z => F z / c, (by simpa only [div_eq_mul_inv] using hF.fun_mul (analyticAt_const (v := c⁻¹))), ?_⟩
  filter_upwards [he] with z hfz him
  rw [hfz him]

theorem UpperGerm.reflected_analytic {f : ℂ → ℂ} {x c : ℝ} (hf : UpperGerm f x)
    (hc : c ^ 2 = 1) (hreal : ∀ᶠ u : ℝ in 𝓝 x, star (f u) = (c : ℂ) * f u) :
    AnalyticAt ℂ (reflectedPair f (fun z => (c : ℂ) * f z)) (x : ℂ) := by
  obtain ⟨F,hF,he⟩ := hf
  have hG : AnalyticAt ℂ (fun z => (c : ℂ) * F z) (x : ℂ) := analyticAt_const.fun_mul hF
  have hg : ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → (c : ℂ) * f z = (c : ℂ) * F z := by
    filter_upwards [he] with z hz him
    rw [hz him]
  have hre : ∀ᶠ u : ℝ in 𝓝 x, F u = star ((c : ℂ) * F u) := by
    filter_upwards [hreal, (Complex.continuous_ofReal.tendsto x).eventually he] with u hu heu
    rw [← heu (by simp), star_mul, show star (c : ℂ) = c by simp, hu]
    have hcC : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
    linear_combination -(f u) * hcC
  exact hF.congr (reflectedPair_real_germ hF hG he hg hre).symm

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
