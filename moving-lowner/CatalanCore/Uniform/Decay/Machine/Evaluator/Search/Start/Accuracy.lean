module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Existence
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.CertificateCheck

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

 theorem run_accurate {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℚ, 0 < ρ → (ρ : ℝ) ≤ ρ₀ →
      ∃ M : ℕ, ∃ δ > (0 : ℝ), ∀ p : Params, p.ρ = ρ → p.M = M →
      ∀ lo hi : Fin n → ℚ,
        (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) →
        (run A lo hi p).isSome := by
  obtain ⟨ρ₀, hρ₀, hcert⟩ := strict_certificate_exists hy
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρbound
  obtain ⟨M, hM, c, hcmem, k, hkmem, hR, hρR, hcR, hc⟩ := hcert ρ hρ hρbound
  obtain ⟨δ, hδ, hsmall⟩ := box_neighborhood x hc.eventually
  refine ⟨M, δ, hδ, ?_⟩
  intro p hpρ hpM lo hi hbox
  have hlohi : ∀ i, lo i ≤ hi i := by
    intro i
    exact_mod_cast (hbox i).1.trans (hbox i).2.1
  have hcheck := check_of_strict hM hρ hR hlohi hρR hcR (hsmall lo hi hbox)
  apply run_of_certificate (c := c) (k := k)
  · simpa only [hpM] using hcmem
  · simpa only [hpM] using hkmem
  · simpa only [hpM, hpρ] using hcheck

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
#print axioms CatalanCore.Uniform.Decay.Machine.Search.StartAux.run_accurate
