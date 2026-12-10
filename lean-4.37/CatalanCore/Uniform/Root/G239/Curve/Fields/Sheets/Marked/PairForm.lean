module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairContinuation
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LocalReflection
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem bounded_pair_form_on_disc {f g : ℂ → ℂ} {a ρ c A : ℝ}
    (hρ : 0 < ρ) (hc : |c|=1)
    (hf : DifferentiableOn ℂ f (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}))
    (hg : DifferentiableOn ℂ g (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} → UpperGerm f x ∧ UpperGerm g x)
    (hsum : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} → star (f x+g x)=f x+g x)
    (hdiff : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} →
      star (f x-g x)=(if x < a then -(c : ℂ) else (c : ℂ))*(f x-g x))
    (hb : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), ‖f z‖ ≤ A ∧ ‖g z‖ ≤ A) :
    ∃ F G : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ AnalyticAt ℂ G (a : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
        f z=F z+G z*(z-a)^(1/2 : ℂ) ∧ g z=F z-G z*(z-a)^(1/2 : ℂ) := by
  have hnear (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)}) :
      ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} :=
    ((isOpen_ball.sdiff isClosed_singleton).preimage Complex.continuous_ofReal).mem_nhds hx
  have hAv : DifferentiableOn ℂ (reflectedPair (pairAverage f g) (pairAverage f g))
      (ball (a : ℂ) ρ \ {(a : ℂ)}) := by
    have hfa : DifferentiableOn ℂ (pairAverage f g) (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}) := (hf.add hg).div_const 2
    apply reflectedPair_holo_on_disc hfa hfa
    intro x hx
    have hAg := ((hreal x hx).1.add (hreal x hx).2).div_const 2
    have hh := hAg.reflected_analytic (by norm_num : (1 : ℝ)^2=1) (by
      filter_upwards [hnear x hx] with t ht
      change star ((f t+g t)/2)=(1 : ℂ)*((f t+g t)/2)
      rw [star_div₀,hsum t ht]
      simp only [star_ofNat,one_mul])
    unfold pairAverage
    simpa only [Complex.ofReal_one,one_mul] using hh
  have hc2 : c^2=1 := by nlinarith [sq_abs c]
  have hCo : DifferentiableOn ℂ (reflectedPair (pairCoefficient f g a false)
      (fun z => (c : ℂ)*pairCoefficient f g a false z)) (ball (a : ℂ) ρ \ {(a : ℂ)}) := by
    have hfc := pairCoefficient_holo_on_disc a false hf hg
    apply reflectedPair_holo_on_disc hfc ((differentiableOn_const (c : ℂ)).mul hfc)
    intro x hx
    have hxa : x ≠ a := by intro he; apply hx.2; simp only [he,Set.mem_singleton_iff]
    apply pairCoefficient_reflected_analytic false hxa (hreal x hx).1 (hreal x hx).2 hc2
    filter_upwards [hnear x hx] with t ht
    have hta : t ≠ a := by intro he; apply ht.2; simp only [he,Set.mem_singleton_iff]
    exact ⟨hta,hdiff t ht⟩
  exact halfPower_form_of_bounded hρ hc hAv hCo hb

theorem bounded_pair_form_of_traces {f g : ℂ → ℂ} {a ρ c A : ℝ}
    (hρ : 0 < ρ) (hc : |c|=1)
    (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} → UpperGerm f x ∧ UpperGerm g x)
    (hsum : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} → star (f x+g x)=f x+g x)
    (hdiff : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} →
      star (f x-g x)=(if x < a then -(c : ℂ) else (c : ℂ))*(f x-g x))
    (hb : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), ‖f z‖ ≤ A ∧ ‖g z‖ ≤ A) :
    ∃ F G : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ AnalyticAt ℂ G (a : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
        f z=F z+G z*(z-a)^(1/2 : ℂ) ∧ g z=F z-G z*(z-a)^(1/2 : ℂ) := by
  exact bounded_pair_form_on_disc hρ hc (hf.mono (fun z hz => hz.2))
    (hg.mono (fun z hz => hz.2)) hreal hsum hdiff hb

#print axioms bounded_pair_form_on_disc

#print axioms bounded_pair_form_of_traces
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
