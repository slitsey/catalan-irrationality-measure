module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.UpperGerm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PowerValues

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology

noncomputable def pairCoefficient (f g : ℂ → ℂ) (e : ℝ) (b : Bool) (z : ℂ) : ℂ :=
  (f z - g z) / 2 * (if b then Complex.sqrt (z - e) else (Complex.sqrt (z - e))⁻¹)

theorem pairCoefficient_upperGerm {f g : ℂ → ℂ} {e x : ℝ} (b : Bool) (hx : x ≠ e)
    (hf : UpperGerm f x) (hg : UpperGerm g x) : UpperGerm (pairCoefficient f g e b) x := by
  obtain ⟨q,hq,hq0,he⟩ := upper_sqrt_germ hx
  have hfactor : UpperGerm (fun z : ℂ => if b then Complex.sqrt (z-e) else (Complex.sqrt (z-e))⁻¹) x := by
    cases b
    · refine ⟨fun z => (q z)⁻¹, hq.fun_inv hq0, ?_⟩
      filter_upwards [he] with z hz him
      simp only [Bool.false_eq_true, ite_false, hz him]
    · exact ⟨q,hq,by simpa only [ite_true] using he⟩
  exact ((hf.sub hg).div_const 2).mul hfactor

theorem pairCoefficient_star {f g : ℂ → ℂ} {e x : ℝ} (b : Bool) (hx : x ≠ e) {σ : ℂ}
    (hσ : star (f x - g x) = σ * (f x - g x)) :
    star (pairCoefficient f g e b x) =
      (if x < e then -σ else σ) * pairCoefficient f g e b x := by
  unfold pairCoefficient
  rw [star_mul, star_div₀, hσ]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, star_inv₀]
  · rw [shifted_sqrt_star hx]
    split_ifs <;> simp only [inv_neg, star_ofNat] <;> ring
  · rw [shifted_sqrt_star hx]
    split_ifs <;> simp only [star_ofNat] <;> ring

theorem pairCoefficient_reflected_analytic {f g : ℂ → ℂ} {e x c : ℝ} (b : Bool)
    (hx : x ≠ e) (hf : UpperGerm f x) (hg : UpperGerm g x) (hc : c ^ 2 = 1)
    (htrace : ∀ᶠ u : ℝ in 𝓝 x, u ≠ e ∧
      star (f u - g u) = (if u < e then -(c : ℂ) else (c : ℂ)) * (f u - g u)) :
    AnalyticAt ℂ (reflectedPair (pairCoefficient f g e b)
      (fun z => (c : ℂ) * pairCoefficient f g e b z)) (x : ℂ) := by
  apply (pairCoefficient_upperGerm b hx hf hg).reflected_analytic hc
  filter_upwards [htrace] with u hu
  have hh := pairCoefficient_star b hu.1 hu.2
  split_ifs at hh <;> simpa only [neg_neg] using hh

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
