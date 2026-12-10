module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-- A family with fixed left-band multipliers has at most one bad phase, even when its gap phases vary. -/
theorem at_most_one_bad_phase {K : Type} (e : Ends) (v : ℤ)
    (w : K → ℂ → Fin 9 → Fin 4 → ℂ → ℂ)
    (hw : ∀ κ t, ‖t‖ = 1 → ∀ I, ∀ x ∈ e.interval I, ∀ k,
      AnalyticAt ℂ (w κ t I k) x ∧ w κ t I k x ≠ 0)
    (hprod : ∀ κ t, ‖t‖ = 1 → ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ x ∈ e.interval I, ∏ k, w κ t I k x = c)
    (hrel : ∀ κ κ' t t', ‖t‖ = 1 → ‖t'‖ = 1 →
      ∃ u : Fin 9 → Fin 4 → ℂ, (∀ I k, ‖u I k‖ = 1) ∧
      (∀ I k z, w κ' t' I k z = u I k * w κ t I k z) ∧
      (u 1 0 = 1 ∧ u 1 2 = 1) ∧ (u 7 0 = (t' / t)⁻¹ ∧ u 7 2 = t' / t))
    {κ κ' : K} {t t' : ℂ} (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1)
    {f f' : Fin 4 → ℂ → ℂ} (hf : e.LimitRow v (w κ t) f)
    (hf' : e.LimitRow v (w κ' t') f')
    (h0 : ∃ z k, z.im ≠ 0 ∧ f k z ≠ 0)
    (h0' : ∃ z k, z.im ≠ 0 ∧ f' k z ≠ 0) : t' = t := by
  obtain ⟨u, hu, hwu, hL, hR⟩ := hrel κ κ' t t' ht ht'
  have h := limit_zero e v (w κ t) (w κ' t') f f' u (t' / t)
    (hw κ t ht) (hprod κ t ht) hu hwu hL hR hf hf' h0 h0'
  exact (div_eq_one_iff_eq (by intro hz; simp [hz] at ht)).mp h

/-- Finitely many offsets and parities give a finite exceptional set of phases. -/
theorem finite_bad_phases {O K : Type} [Fintype O] (e : Ends) (v : O → ℤ)
    (w : O → K → ℂ → Fin 9 → Fin 4 → ℂ → ℂ)
    (hw : ∀ o κ t, ‖t‖ = 1 → ∀ I, ∀ x ∈ e.interval I, ∀ k,
      AnalyticAt ℂ (w o κ t I k) x ∧ w o κ t I k x ≠ 0)
    (hprod : ∀ o κ t, ‖t‖ = 1 → ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ x ∈ e.interval I, ∏ k, w o κ t I k x = c)
    (hrel : ∀ o κ κ' t t', ‖t‖ = 1 → ‖t'‖ = 1 →
      ∃ u : Fin 9 → Fin 4 → ℂ, (∀ I k, ‖u I k‖ = 1) ∧
      (∀ I k z, w o κ' t' I k z = u I k * w o κ t I k z) ∧
      (u 1 0 = 1 ∧ u 1 2 = 1) ∧ (u 7 0 = (t' / t)⁻¹ ∧ u 7 2 = t' / t)) :
    ∃ S : Finset ℂ, ∀ o κ t, ‖t‖ = 1 → t ∉ S →
      ∀ f, e.LimitRow (v o) (w o κ t) f → ∀ z k, z.im ≠ 0 → f k z = 0 := by
  classical
  have hone : ∀ o, ∃ b : ℂ, ∀ κ t, ‖t‖ = 1 → t ≠ b →
      ∀ f, e.LimitRow (v o) (w o κ t) f → ∀ z k, z.im ≠ 0 → f k z = 0 := by
    intro o
    by_cases h : ∃ κ t f, ‖t‖ = 1 ∧ e.LimitRow (v o) (w o κ t) f ∧
        ∃ z k, z.im ≠ 0 ∧ f k z ≠ 0
    · obtain ⟨κ₀, t₀, f₀, ht₀, hf₀, hnon₀⟩ := h
      refine ⟨t₀, ?_⟩
      intro κ t ht hne f hf z k hz
      by_contra hn
      exact hne (at_most_one_bad_phase e (v o) (w o) (hw o) (hprod o)
        (hrel o) ht₀ ht hf₀ hf hnon₀ ⟨z, k, hz, hn⟩)
    · refine ⟨1, ?_⟩
      intro κ t ht _ f hf z k hz
      by_contra hn
      exact h ⟨κ, t, f, ht, hf, z, k, hz, hn⟩
  choose b hb using hone
  refine ⟨Finset.univ.image b, ?_⟩
  intro o κ t ht hnot
  apply hb o κ t ht
  intro heq
  apply hnot
  exact Finset.mem_image.mpr ⟨o, Finset.mem_univ _, heq.symm⟩

end CatalanCore.Uniform.Decay.Machine.RH
