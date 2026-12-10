module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.UniformContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.TrueTransitions

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Uniformly bounded factors turn separate convergence into convergence of their product. -/
theorem norm_product_sub_le (a b c d : Mat) (A B η : ℝ) (hη : 0 ≤ η)
    (ha : ‖a - c‖ ≤ η) (hb : ‖b - d‖ ≤ η) (hc : ‖c‖ ≤ A) (hd : ‖d‖ ≤ B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖a * b - c * d‖ ≤ η * (B + η) + A * η := by
  have hbn : ‖b‖ ≤ B + η := by
    have hh := norm_le_norm_sub_add b d
    linarith
  calc
    _ = ‖(a - c) * b + c * (b - d)‖ := by congr 1; noncomm_ring
    _ ≤ ‖(a - c) * b‖ + ‖c * (b - d)‖ := norm_add_le _ _
    _ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ := add_le_add
      (mul_le_mul ha hbn (norm_nonneg _) hη)
      (mul_le_mul hc hb (norm_nonneg _) hA)

/-- Exact chart ratios uniformly approach the compact family of model ratios. -/
theorem Charts.transition_converges {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D)
    (T : ℂ → ℂ → Offset P → Fin 2 → Transition X.cover 4)
    (hT : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity i j,
      ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        (T κ t o parity).Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * n) →
      ∀ o (Q : Transition X.cover 4),
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        Q.Q i j z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹) →
      ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j,
        ‖Q.Q i j z - (T (gapPhase C n) t o ⟨n % 2, Nat.mod_lt n (by norm_num)⟩).Q i j z‖ ≤ ε := by
  classical
  have hpair : ∀ i j : Fin X.count, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * n) →
      ∀ o (Q : Transition X.cover 4),
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        Q.Q i j z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹) →
      ∀ z ∈ X.cover.U i ∩ X.cover.U j,
        ‖Q.Q i j z - (T (gapPhase C n) t o ⟨n % 2, Nat.mod_lt n (by norm_num)⟩).Q i j z‖ ≤ ε := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact Eventually.of_forall fun n t ht k hk o Q hQ z hz => by
        rw [Q.self i z hz.1, (T _ _ _ _).self i z hz.1]
        simpa using hε.le
    · let K := closure (X.cover.U i ∩ X.cover.U j)
      have hK := X.overlap_compact hij
      have hKi : K ⊆ X.large i \ marked C := fun z hz =>
        ⟨(X.overlap_subset i j hz).1, X.overlap_avoids_marked hij z (X.overlap_subset i j hz)⟩
      have hKj : K ⊆ X.large j \ marked C := fun z hz =>
        ⟨(X.overlap_subset i j hz).2, X.overlap_avoids_marked hij z (X.overlap_subset i j hz)⟩
      obtain ⟨A, hA, hbA⟩ := (X.chart i).model_bounded K hK hKi
      obtain ⟨B, hB, hbB⟩ := (X.chart j).model_bounded K hK hKj
      let η := min 1 (ε / (A + B + 1))
      have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
      have hη1 : η ≤ 1 := min_le_left _ _
      have hηε : η * (A + B + 1) ≤ ε := by
        calc
          _ ≤ (ε / (A + B + 1)) * (A + B + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = _ := div_mul_cancel₀ ε (by positivity)
      filter_upwards [(X.chart i).limit K hK hKi η hη,
        (X.chart j).inverse_limit K hK hKj η hη,
        eventually_ge_atTop (X.chart j).start] with n hni hnj hnstart
      intro t ht k hk o Q hQ
      apply norm_le_of_nonreal ((X.cover.isOpen i).inter (X.cover.isOpen j))
        ((Q.holo i j).continuousOn.sub ((T _ _ _ _).holo i j).continuousOn) ε
      intro z hz him
      change ‖Q.Q i j z - (T _ _ _ _).Q i j z‖ ≤ ε
      rw [hQ i j z hz him, hT _ t (gapPhase_norm C n) ht o _ i j z hz him,
        normalized_ratio (X.chart i) (X.chart j) hnstart ht hk o (X.U_subset_large j hz.2) him]
      have hzK : z ∈ K := subset_closure hz
      have he := norm_product_sub_le _ _ _ _ A B η hη.le
        (hni t ht k hk o z hzK him) (hnj t ht k hk o z hzK him)
        (hbA _ t (gapPhase_norm C n) ht o _ z hzK him).1
        (hbB _ t (gapPhase_norm C n) ht o _ z hzK him).2 hA.le hB.le
      calc
        _ ≤ η * (B + η) + A * η := he
        _ ≤ η * (B + 1) + A * η := by nlinarith
        _ = η * (A + B + 1) := by ring
        _ ≤ ε := hηε
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i j, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * n) → ∀ o (Q : Transition X.cover 4),
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        Q.Q i j z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹) →
      ∀ z ∈ X.cover.U i ∩ X.cover.U j,
        ‖Q.Q i j z - (T (gapPhase C n) t o ⟨n % 2, Nat.mod_lt n (by norm_num)⟩).Q i j z‖ ≤ ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    exact hpair i
  filter_upwards [hall] with n hn
  intro t ht k hk o Q hQ i j
  exact hn i j t ht k hk o Q hQ

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
