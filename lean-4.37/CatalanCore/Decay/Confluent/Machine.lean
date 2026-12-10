module

public import CatalanCore.Decay.Confluent.TheoremA
public import CatalanCore.Uniform.Decay.Machine.Cert

@[expose] public section

/-!
# DE-P1J: the Machine wrapper for lattice sites with confluent pairs

`decayBound_of_weak_duality_confluent` is `Machine.decayBound_of_weak_duality` with `WeakHypConf` and
`partitionZConf` (same-site factor `ε = n^{-2/α}`) in place of `WeakHyp` and `partitionZ`.
-/

namespace CatalanCore.Decay.Confluent
open Filter Polynomial CatalanCore.Uniform CatalanCore.Uniform.Decay.Machine
  CatalanCore.Decay.TheoremA CatalanCore.Decay.WeakGas

theorem decayBound_of_weak_duality_confluent {κ P J : Type} [Fintype κ] [DecidableEq κ]
    [Fintype P] [Fintype J] {X : κ → Type*} [∀ k, MeasurableSpace (X k)]
    (m : ∀ k, MeasureTheory.Measure (X k)) [∀ k, MeasureTheory.SigmaFinite (m k)]
    (φ : P → ∀ k, X k → ℂ) (cc : P → κ → ℝ) (V a : ∀ k, X k → ℝ)
    (ρ : P → J → MeasureTheory.Measure ℂ) [∀ p j, MeasureTheory.IsFiniteMeasure (ρ p j)]
    (w : P → J → ℝ) {b A α : ℝ} (T ℓ d : κ → ℝ) (N : ℕ → κ → ℕ) {CN : ℝ}
    (Λ Λc : ℕ → ∀ k, Finset (X k)) (Γ : ∀ k, Set (X k)) {C0 RΛ d0 : ℝ}
    (hyp : WeakHypConf m φ cc V a ρ w b A α T ℓ d N CN Λ Λc Γ C0 RΛ d0)
    (Fam : PolyFamily) (scale : Fam.ι → ℕ) (c : ℝ) (κn An : ℕ → ℝ) (κ0 : ℝ)
    (hκ : ∀ η > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ κ0 + η)
    (hA : ∀ η > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (η * (n : ℝ) ^ 2))
    (hA0 : ∀ n, 0 ≤ An n)
    (hREP : ∀ (n : ℕ) (u : Fam.ι × ℂ),
      (Fam.Adm u.1 ∧ scale u.1 = n ∧ ‖u.2 - (Fam.const : ℂ)‖ ≤ Real.exp (-c * (n : ℝ))) →
        ‖((Fam.Q u.1).map (algebraMap ℚ ℂ)).eval u.2‖ ≤
          Real.exp (κn n * (n : ℝ) ^ 2) * An n *
          partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) m φ cc
            (fun k x => Real.exp (-(n : ℝ) * V k x))
            (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n) (Λc n)) :
    DecayBound Fam scale 2 (dualValue T ℓ d (Qval w ρ) - κ0) c := by
  refine decayBound_of_uniform Fam scale 2 ?_
  intro ε hε
  have := weak_duality_vector_confluent m φ cc V a ρ w T ℓ d N Λ Λc Γ hyp
    (fun _ (u : Fam.ι × ℂ) => ‖((Fam.Q u.1).map (algebraMap ℚ ℂ)).eval u.2‖)
    (fun n (u : Fam.ι × ℂ) => Fam.Adm u.1 ∧ scale u.1 = n ∧
      ‖u.2 - (Fam.const : ℂ)‖ ≤ Real.exp (-c * (n : ℝ)))
    κn An κ0 hκ hA hA0
    (fun n u hu => by rw [norm_norm]; exact hREP n u hu) ε hε
  refine this.mono fun n hn u hu => ?_
  have := hn u hu
  rwa [norm_norm] at this

end CatalanCore.Decay.Confluent

#print axioms CatalanCore.Decay.Confluent.signed_plane_bound_conf
#print axioms CatalanCore.Decay.Confluent.interaction_le_conf
#print axioms CatalanCore.Decay.Confluent.partitionZConf_le
#print axioms CatalanCore.Decay.Confluent.Z_bound_conf
#print axioms CatalanCore.Decay.Confluent.weak_duality_vector_confluent
#print axioms CatalanCore.Decay.Confluent.decayBound_of_weak_duality_confluent
