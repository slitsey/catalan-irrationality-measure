module

public import CatalanCore.Decay.TheoremA
public import CatalanCore.Uniform.Measure.NV0

@[expose] public section

/-!
# Theorem A feeds the decay interface `HasScaledDecayD` (row D00)

`hasScaledDecayD_of_weak_duality`: the uniform bound of Theorem A (`weak_duality_vector`), for the
family of values `Fam.evalR i (Fam.const + t)`, `t` in the disc of radius `exp (-c scale)`, is
`HasScaledDecayD Fam scale 2 (D - κ₀) c`.
-/

open Filter CatalanCore.Uniform CatalanCore.Decay.TheoremA CatalanCore.Decay.WeakGas

namespace CatalanCore.Decay.WeakDecay

/-- The decay bound `exp (-(D - ε) scale²)` on the disc `|t| ≤ exp (-c scale)`, for all large gas
sizes `n = scale i`, is `HasScaledDecayD` at `d = 2`. -/
theorem hasScaledDecayD_of_uniform (Fam : PolyFamily) (scale : Fam.ι → ℕ) {c D : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u : Fam.ι × ℝ,
      (Fam.Adm u.1 ∧ scale u.1 = n ∧ |u.2| ≤ Real.exp (-c * (n : ℝ))) →
        ‖Fam.evalR u.1 (Fam.const + u.2)‖ ≤ Real.exp (-(D - ε) * (n : ℝ) ^ 2)) :
    HasScaledDecayD Fam scale 2 D c := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp (h ε hε)
  refine ⟨R0, fun i hi hR t ht => ?_⟩
  have hs : (0 : ℝ) ≤ (scale i : ℝ) := Nat.cast_nonneg _
  have ht' : |t| ≤ Real.exp (-c * (scale i : ℝ)) :=
    ht.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε.le hs]))
  have := hR0 (scale i) hR (i, t) ⟨hi, rfl, ht'⟩
  simpa [Real.norm_eq_abs] using this

/-- **Theorem A, as a `HasScaledDecayD` certificate.**  A gas (`WeakHyp`) with the representation
`|Fam.evalR i (const + t)| ≤ e^{κ_n n²} A_n 𝒵_n`, `n = scale i`, `|t| ≤ e^{-c n}`, gives
`HasScaledDecayD Fam scale 2 (D(σ, ℓ) - κ₀) c`. -/
theorem hasScaledDecayD_of_weak_duality {κ P J : Type} [Fintype κ] [DecidableEq κ] [Fintype P]
    [Fintype J] {X : κ → Type*} [∀ k, MeasurableSpace (X k)]
    (m : ∀ k, MeasureTheory.Measure (X k)) [∀ k, MeasureTheory.SigmaFinite (m k)]
    (φ : P → ∀ k, X k → ℂ) (cc : P → κ → ℝ) (V a : ∀ k, X k → ℝ)
    (ρ : P → J → MeasureTheory.Measure ℂ) [∀ p j, MeasureTheory.IsFiniteMeasure (ρ p j)]
    (w : P → J → ℝ) {b A α : ℝ} (T ℓ d : κ → ℝ) (N : ℕ → κ → ℕ) {CN : ℝ}
    (Λ : ℕ → ∀ k, Finset (X k)) {C0 RΛ d0 : ℝ}
    (hyp : WeakHyp m φ cc V a ρ w b A α T ℓ d N CN Λ C0 RΛ d0)
    (Fam : PolyFamily) (scale : Fam.ι → ℕ) (c : ℝ) (κn An : ℕ → ℝ) (κ0 : ℝ)
    (hκ : ∀ η > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ κ0 + η)
    (hA : ∀ η > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (η * (n : ℝ) ^ 2))
    (hA0 : ∀ n, 0 ≤ An n)
    (hREP : ∀ (n : ℕ) (u : Fam.ι × ℝ),
      (Fam.Adm u.1 ∧ scale u.1 = n ∧ |u.2| ≤ Real.exp (-c * (n : ℝ))) →
        ‖Fam.evalR u.1 (Fam.const + u.2)‖ ≤ Real.exp (κn n * (n : ℝ) ^ 2) * An n *
          partitionZ m φ cc (fun k x => Real.exp (-(n : ℝ) * V k x))
            (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n)) :
    HasScaledDecayD Fam scale 2 (dualValue T ℓ d (Qval w ρ) - κ0) c := by
  refine hasScaledDecayD_of_uniform Fam scale ?_
  intro ε hε
  have := weak_duality_vector m φ cc V a ρ w T ℓ d N Λ hyp
    (fun n (u : Fam.ι × ℝ) => Fam.evalR u.1 (Fam.const + u.2))
    (fun n (u : Fam.ι × ℝ) => Fam.Adm u.1 ∧ scale u.1 = n ∧ |u.2| ≤ Real.exp (-c * (n : ℝ)))
    κn An κ0 hκ hA hA0 hREP ε hε
  refine this.mono fun n hn u hu => ?_
  exact hn u hu

end CatalanCore.Decay.WeakDecay

#print axioms CatalanCore.Decay.SignedEnergy.signed_plane_bound
#print axioms CatalanCore.Decay.WeakGas.interaction_le
#print axioms CatalanCore.Decay.WeakGas.partitionZ_le
#print axioms CatalanCore.Decay.TheoremA.Z_bound
#print axioms CatalanCore.Decay.TheoremA.weak_duality_vector
#print axioms CatalanCore.Decay.WeakDecay.hasScaledDecayD_of_weak_duality
