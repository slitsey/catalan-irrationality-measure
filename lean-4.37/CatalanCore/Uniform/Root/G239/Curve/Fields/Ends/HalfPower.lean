module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.BoundedLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Subpole
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Reconstruction

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric
open CatalanCore.Uniform.Decay.Machine.RH

theorem poleAt_zero_of_bounded {f : ℂ → ℂ} {e ρ A : ℝ} (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ (reflectedPair f f) (ball (e : ℂ) ρ \ {(e : ℂ)}))
    (hb : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ), ‖f z‖ ≤ A) :
    PoleAt 0 e f := poleAt_of_reflected_residue hρ hh (upper_bounded_subpole hb) (upper_bounded_subpole hb)

theorem halfPower_form_of_bounded {f g : ℂ → ℂ} {e ρ c A : ℝ} (hρ : 0 < ρ) (hc : |c| = 1)
    (hAv : DifferentiableOn ℂ (reflectedPair (pairAverage f g) (pairAverage f g)) (ball (e : ℂ) ρ \ {(e : ℂ)}))
    (hCo : DifferentiableOn ℂ (reflectedPair (pairCoefficient f g e false)
      (fun z => (c : ℂ) * pairCoefficient f g e false z)) (ball (e : ℂ) ρ \ {(e : ℂ)}))
    (hb : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ), ‖f z‖ ≤ A ∧ ‖g z‖ ≤ A) :
    ∃ a b : ℂ → ℂ, AnalyticAt ℂ a (e : ℂ) ∧ AnalyticAt ℂ b (e : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im →
        f z = a z + b z * (z-e) ^ (1/2 : ℂ) ∧ g z = a z - b z * (z-e) ^ (1/2 : ℂ) := by
  have htF := upper_bounded_subpole (hb.mono fun z hz => hz.1)
  have htG := upper_bounded_subpole (hb.mono fun z hz => hz.2)
  have htA := pairAverage_residue htF htG
  obtain ⟨a,ha,hea⟩ := poleAt_of_reflected_residue hρ hAv htA htA
  obtain ⟨b,hbA,heb⟩ := reflected_subpole_extension hρ hc hCo (pairCoefficient_subpole_of_bounded hb)
  refine ⟨a,b,ha,hbA,?_⟩
  filter_upwards [hea,heb,self_mem_nhdsWithin] with z hzA hzB hz him
  have hzne : z ≠ (e : ℂ) := by simpa only [mem_compl_iff,mem_singleton_iff] using hz
  have he := pair_reconstruction f g e false hzne
  simpa only [Bool.false_eq_true, ite_false, hzA him, hzB him, Complex.ofReal_zero, zero_div, zero_add] using he

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
