module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.SingularRow

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Matrix

/-- The finite-point conditions for a row, before choosing its normalization. -/
structure IsLocalRow (p : Tuple) (t k : ℂ) (v : ℂ → Fin 4 → ℂ) : Prop where
  holo : DifferentiableOn ℂ v {z | z.im ≠ 0}
  jump : ∀ x : ℝ, x ≠ -1 → x ≠ 0 → x ≠ 1 → ∃ F : ℂ → Fin 4 → ℂ, AnalyticAt ℂ F x ∧
    ∀ᶠ z in 𝓝 (x : ℂ), (0 < z.im → v z = F z) ∧ (z.im < 0 → v z ᵥ* Beta.jump p t k x z = F z)
  zero : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖v z‖ ≤ C
  one : ∃ C : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → ‖v z‖ ≤ C
  neg_one : ∃ C : ℝ, ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ‖v z 0‖ ≤ C ∧ ‖v z 1‖ ≤ C ∧
    ‖v z 2‖ ≤ C * ‖z + 1‖ ^ (-1 / 2 : ℝ) ∧ ‖v z 3‖ ≤ C

theorem IsLocalRow.add {p : Tuple} {t k : ℂ} {v w : ℂ → Fin 4 → ℂ}
    (hv : IsLocalRow p t k v) (hw : IsLocalRow p t k w) : IsLocalRow p t k (v + w) where
  holo := hv.holo.add hw.holo
  jump := by
    intro a hn h0 h1
    obtain ⟨F, hF, hrelF⟩ := hv.jump a hn h0 h1
    obtain ⟨G, hG, hrelG⟩ := hw.jump a hn h0 h1
    refine ⟨F + G, hF.add hG, ?_⟩
    filter_upwards [hrelF, hrelG] with z hzF hzG
    constructor
    · intro hi
      change v z + w z = F z + G z
      rw [hzF.1 hi, hzG.1 hi]
    · intro hi
      change (v z + w z) ᵥ* Beta.jump p t k a z = F z + G z
      rw [Matrix.add_vecMul, hzF.2 hi, hzG.2 hi]
  zero := by
    obtain ⟨C, hC⟩ := hv.zero
    obtain ⟨D, hD⟩ := hw.zero
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with z hzC hzD
    exact fun hi => (norm_add_le (v z) (w z)).trans (add_le_add (hzC hi) (hzD hi))
  one := by
    obtain ⟨C, hC⟩ := hv.one
    obtain ⟨D, hD⟩ := hw.one
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with z hzC hzD
    exact fun hi => (norm_add_le (v z) (w z)).trans (add_le_add (hzC hi) (hzD hi))
  neg_one := by
    obtain ⟨C, hC⟩ := hv.neg_one
    obtain ⟨D, hD⟩ := hw.neg_one
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with z hzC hzD
    intro hi
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hzC hi
    obtain ⟨hd0, hd1, hd2, hd3⟩ := hzD hi
    refine ⟨(norm_add_le _ _).trans (add_le_add hc0 hd0),
      (norm_add_le _ _).trans (add_le_add hc1 hd1), ?_,
      (norm_add_le _ _).trans (add_le_add hc3 hd3)⟩
    exact (norm_add_le _ _).trans (by simpa only [add_mul] using add_le_add hc2 hd2)

theorem IsLocalRow.smul {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsLocalRow p t k v) (a : ℂ) : IsLocalRow p t k (a • v) where
  holo := hv.holo.const_smul a
  jump := by
    intro x hn h0 h1
    obtain ⟨F, hF, hrel⟩ := hv.jump x hn h0 h1
    refine ⟨a • F, hF.const_smul, ?_⟩
    filter_upwards [hrel] with z hz
    constructor
    · intro hi
      change a • v z = a • F z
      rw [hz.1 hi]
    · intro hi
      change (a • v z) ᵥ* Beta.jump p t k x z = a • F z
      rw [Matrix.smul_vecMul, hz.2 hi]
  zero := by
    obtain ⟨C, hC⟩ := hv.zero
    refine ⟨‖a‖ * C, ?_⟩
    filter_upwards [hC] with z hz
    intro hi
    change ‖a • v z‖ ≤ ‖a‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hz hi) (norm_nonneg a)
  one := by
    obtain ⟨C, hC⟩ := hv.one
    refine ⟨‖a‖ * C, ?_⟩
    filter_upwards [hC] with z hz
    intro hi
    change ‖a • v z‖ ≤ ‖a‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hz hi) (norm_nonneg a)
  neg_one := by
    obtain ⟨C, hC⟩ := hv.neg_one
    refine ⟨‖a‖ * C, ?_⟩
    filter_upwards [hC] with z hz
    intro hi
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hz hi
    change ‖a * v z 0‖ ≤ ‖a‖ * C ∧ ‖a * v z 1‖ ≤ ‖a‖ * C ∧
      ‖a * v z 2‖ ≤ (‖a‖ * C) * ‖z + 1‖ ^ (-1 / 2 : ℝ) ∧ ‖a * v z 3‖ ≤ ‖a‖ * C
    simp only [norm_mul]
    refine ⟨mul_le_mul_of_nonneg_left hc0 (norm_nonneg _),
      mul_le_mul_of_nonneg_left hc1 (norm_nonneg _), ?_,
      mul_le_mul_of_nonneg_left hc3 (norm_nonneg _)⟩
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc2 (norm_nonneg a)

theorem polynomialRow_local {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) :
    IsLocalRow p t k (polynomialRow t k x) where
  holo := polynomialRow_holo hp t k x
  jump := polynomialRow_jump hp t k x
  zero := polynomialRow_regular_endpoint_bound hp t k x (Or.inl rfl)
  one := polynomialRow_regular_endpoint_bound hp t k x (Or.inr rfl)
  neg_one := polynomialRow_negative_endpoint_bound hp t k x

#print axioms IsLocalRow.add
#print axioms IsLocalRow.smul

end CatalanCore.Uniform.Decay.Machine.RH.Beta
