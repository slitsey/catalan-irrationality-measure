module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.UniformBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Local parameter continuity gives uniform continuity of the complete model transitions. -/
theorem Charts.model_uniform_continuous {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (T : ℂ → ℂ → Offset P → Fin 2 → Transition X.cover 4)
    (hT : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity i j,
      ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      (T κ t o parity).Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    (κ t : ℂ) (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℂ × ℂ in 𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}] (κ, t),
      ∀ o parity i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j,
        ‖(T p.1 p.2 o parity).Q i j z - (T κ t o parity).Q i j z‖ ≤ ε := by
  classical
  let l := 𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}] (κ, t)
  have hpair : ∀ i j : Fin X.count, ∀ᶠ p : ℂ × ℂ in l,
      ∀ o parity z, z ∈ X.cover.U i ∩ X.cover.U j →
        ‖(T p.1 p.2 o parity).Q i j z - (T κ t o parity).Q i j z‖ ≤ ε := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact Eventually.of_forall fun p o parity z hz => by
        rw [(T p.1 p.2 o parity).self i z hz.1, (T κ t o parity).self i z hz.1]
        simpa using hε.le
    · let K := closure (X.cover.U i ∩ X.cover.U j)
      have hK := X.overlap_compact hij
      have hKi : K ⊆ X.large i \ marked C := fun z hz =>
        ⟨(X.overlap_subset i j hz).1, X.overlap_avoids_marked hij z (X.overlap_subset i j hz)⟩
      have hKj : K ⊆ X.large j \ marked C := fun z hz =>
        ⟨(X.overlap_subset i j hz).2, X.overlap_avoids_marked hij z (X.overlap_subset i j hz)⟩
      obtain ⟨A, hA, hbA⟩ := (X.chart i).model_bounded K hK hKi
      obtain ⟨B, hB, hbB⟩ := (X.chart j).model_bounded K hK hKj
      let η : ℝ := ε / (A + B + 1)
      have hη : 0 < η := div_pos hε (by positivity)
      have hηbound : η * (A + B) ≤ ε := by
        calc
          _ ≤ η * (A + B + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
          _ = ε := div_mul_cancel₀ ε (by positivity)
      have hi := (X.chart i).model_continuous K hK hKi κ t hκ ht η hη
      have hj := (X.chart j).model_continuous K hK hKj κ t hκ ht η hη
      filter_upwards [hi, hj, self_mem_nhdsWithin] with p hpi hpj hpunit
      intro o parity
      apply norm_le_of_nonreal ((X.cover.isOpen i).inter (X.cover.isOpen j))
        (((T p.1 p.2 o parity).holo i j).continuousOn.sub ((T κ t o parity).holo i j).continuousOn) ε
      intro z hz him
      change ‖(T p.1 p.2 o parity).Q i j z - (T κ t o parity).Q i j z‖ ≤ ε
      rw [hT p.1 p.2 hpunit.1 hpunit.2 o parity i j z hz him,
        hT κ t hκ ht o parity i j z hz him]
      have hk : z ∈ K := subset_closure hz
      have hdi := (hpi o parity z hk him).1
      have hdj := (hpj o parity z hk him).2
      have hbj := (hbB p.1 p.2 hpunit.1 hpunit.2 o parity z hk him).2
      have hai := (hbA κ t hκ ht o parity z hk him).1
      calc
        _ = ‖((X.chart i).M p.1 p.2 o parity z - (X.chart i).M κ t o parity z) *
            ((X.chart j).M p.1 p.2 o parity z)⁻¹ +
            (X.chart i).M κ t o parity z *
              (((X.chart j).M p.1 p.2 o parity z)⁻¹ - ((X.chart j).M κ t o parity z)⁻¹)‖ := by
          congr 1
          noncomm_ring
        _ ≤ ‖((X.chart i).M p.1 p.2 o parity z - (X.chart i).M κ t o parity z) *
            ((X.chart j).M p.1 p.2 o parity z)⁻¹‖ +
            ‖(X.chart i).M κ t o parity z *
              (((X.chart j).M p.1 p.2 o parity z)⁻¹ - ((X.chart j).M κ t o parity z)⁻¹)‖ := norm_add_le _ _
        _ ≤ ‖(X.chart i).M p.1 p.2 o parity z - (X.chart i).M κ t o parity z‖ *
            ‖((X.chart j).M p.1 p.2 o parity z)⁻¹‖ +
            ‖(X.chart i).M κ t o parity z‖ *
              ‖((X.chart j).M p.1 p.2 o parity z)⁻¹ - ((X.chart j).M κ t o parity z)⁻¹‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ η * B + A * η := add_le_add
          (mul_le_mul hdi hbj (norm_nonneg _) hη.le)
          (mul_le_mul hai hdj (norm_nonneg _) hA.le)
        _ = η * (A + B) := by ring
        _ ≤ ε := hηbound
  have he : ∀ᶠ p : ℂ × ℂ in l, ∀ i j, ∀ o parity z,
      z ∈ X.cover.U i ∩ X.cover.U j →
      ‖(T p.1 p.2 o parity).Q i j z - (T κ t o parity).Q i j z‖ ≤ ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact hpair i j
  filter_upwards [he] with p hp
  intro o parity i j
  exact hp i j o parity

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
