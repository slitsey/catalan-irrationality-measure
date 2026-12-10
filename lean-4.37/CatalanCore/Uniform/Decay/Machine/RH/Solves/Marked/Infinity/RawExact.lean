module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.RawMatrix
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Matrix
open scoped Matrix.Norms.Operator

theorem rawFrame_exact {U : Set ℂ} (hU : IsOpen U)
    (hregular : (-1 : ℂ) ∉ U ∧ (0 : ℂ) ∉ U ∧ (1 : ℂ) ∉ U)
    (p : Beta.Tuple) (t k : ℂ) (d : Fin 4 → ℂ → ℂ) (s q : ℂ → ℂ)
    (hd : ∀ z ∈ U, ∀ a, AnalyticAt ℂ (d a) z)
    (hd0 : ∀ z ∈ U, ∀ a, d a z ≠ 0)
    (hs : DifferentiableOn ℂ s {z | z ∈ U ∧ z.im ≠ 0})
    (hq : DifferentiableOn ℂ q {z | z ∈ U ∧ z.im ≠ 0})
    (J : ℝ → ℂ → Fin 2 → ℂ)
    (hJ : ∀ x : ℝ, (x : ℂ) ∈ U → ∀ z, Beta.jump p t k x z = shear (J x z 0) (J x z 1))
    (hg : ∀ x : ℝ, (x : ℂ) ∈ U → ∃ S Q : ℂ → ℂ,
      AnalyticAt ℂ S (x : ℂ) ∧ AnalyticAt ℂ Q (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
        (0 < z.im → s z = S z ∧ q z = Q z) ∧
        (z.im < 0 → s z + d 0 z * J x z 0 = S z ∧ q z + d 1 z * J x z 1 = Q z)) :
    SimpleEnd.ExactFrame U p t k (fun z => rawFrame (fun a => d a z) (s z) (q z)) := by
  refine ⟨hU, hregular, ?_, ?_, ?_⟩
  · intro z hz _
    exact rawFrame_unit _ _ _ (hd0 z hz)
  · intro z hz
    have hN : IsOpen {w : ℂ | w ∈ U ∧ w.im ≠ 0} := hU.inter SimpleEnd.nonreal_open
    exact (rawFrame_analytic (hd z hz.1) (hs.analyticAt (hN.mem_nhds hz))
      (hq.analyticAt (hN.mem_nhds hz))).differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨S, Q, hS, hQ, hrel⟩ := hg x hx
    refine ⟨fun z => rawFrame (fun a => d a z) (S z) (Q z),
      rawFrame_analytic (hd x hx) hS hQ, rawFrame_unit _ _ _ (hd0 x hx), ?_⟩
    filter_upwards [hrel] with z hz
    constructor
    · intro him
      rw [(hz.1 him).1, (hz.1 him).2]
    · intro him
      rw [hJ x hx z, rawFrame_mul_shear, (hz.2 him).1, (hz.2 him).2]

#print axioms rawFrame_exact

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
