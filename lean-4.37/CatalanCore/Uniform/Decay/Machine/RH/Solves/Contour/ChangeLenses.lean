module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensRatio
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UniformProduct
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UniformInverse
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

set_option maxHeartbeats 600000 in
theorem local_lens_change_limits {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U : Set ℂ}
    (A : Local P C δ D U) (E : Lenses) (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U \ marked C)
    (hRel : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖lensRatio C D E j t k o z-1‖ ≤ ε) :
    (∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖normalizedFrame P C E A.F j t k o z-A.M (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖(normalizedFrame P C E A.F j t k o z)⁻¹-(A.M (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z)⁻¹‖ ≤ ε) := by
  obtain ⟨B,hB,hbound⟩ := A.model_bounded K hK hKU
  let S : ℕ → Set ((ℂ × ℂ) × Offset P × ℂ) := fun j =>
    {a | ‖a.1.1‖ = 1 ∧ ‖a.1.2‖ ≤ Real.exp (-δ*j) ∧ a.2.2 ∈ K ∧ a.2.2.im ≠ 0}
  let F : ℕ → ((ℂ × ℂ) × Offset P × ℂ) → Mat := fun j a => normalizedFrame P C D A.F j a.1.1 a.1.2 a.2.1 a.2.2
  let M : ℕ → ((ℂ × ℂ) × Offset P × ℂ) → Mat := fun j a => A.M (gapPhase C j) a.1.1 a.2.1 ⟨j%2,Nat.mod_lt j (by norm_num)⟩ a.2.2
  let R : ℕ → ((ℂ × ℂ) × Offset P × ℂ) → Mat := fun j a => lensRatio C D E j a.1.1 a.1.2 a.2.1 a.2.2
  have hMn : ∀ j a, a ∈ S j → ‖M j a‖ ≤ B := fun j a ha =>
    (hbound (gapPhase C j) a.1.1 (gapPhase_norm C j) ha.1 a.2.1 _ a.2.2 ha.2.2.1 ha.2.2.2).1
  have hMin : ∀ j a, a ∈ S j → ‖(M j a)⁻¹‖ ≤ B := fun j a ha =>
    (hbound (gapPhase C j) a.1.1 (gapPhase_norm C j) ha.1 a.2.1 _ a.2.2 ha.2.2.1 ha.2.2.2).2
  have hFn : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ a ∈ S j, ‖F j a-M j a‖ ≤ ε := by
    intro ε hε
    filter_upwards [A.limit K hK hKU ε hε] with j hj a ha
    exact hj a.1.1 ha.1 a.1.2 ha.2.1 a.2.1 a.2.2 ha.2.2.1 ha.2.2.2
  have hFin : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ a ∈ S j, ‖(F j a)⁻¹-(M j a)⁻¹‖ ≤ ε := by
    intro ε hε
    filter_upwards [A.inverse_limit K hK hKU ε hε] with j hj a ha
    exact hj a.1.1 ha.1 a.1.2 ha.2.1 a.2.1 a.2.2 ha.2.2.1 ha.2.2.2
  have hRn : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ a ∈ S j, ‖R j a-1‖ ≤ ε := by
    intro ε hε
    filter_upwards [hRel ε hε] with j hj a ha
    exact hj a.1.1 ha.1 a.1.2 ha.2.1 a.2.1 a.2.2 ha.2.2.1 ha.2.2.2
  have hRu : ∀ᶠ j : ℕ in atTop, ∀ a ∈ S j, IsUnit (R j a) :=
    Eventually.of_forall (fun j a ha => lensRatio_unit C D E j a.1.1 a.1.2 a.2.1 a.2.2)
  have hRi := uniform_inverse_limit_on S R (fun _ _ => (1 : Mat)) (B := 1) (by norm_num) hRu
    (fun _ _ _ => isUnit_one) (fun _ _ _ => by simp) hRn
  have hprod := uniform_product_limit_on S F R M (fun _ _ => (1 : Mat)) (A := B) (B := 1) hB.le (by norm_num) hMn
    (fun _ _ _ => by simp) hFn hRn
  have hprodI := uniform_product_limit_on S (fun j a => (R j a)⁻¹) (fun j a => (F j a)⁻¹)
    (fun _ _ => (1 : Mat)) (fun j a => (M j a)⁻¹) (A := 1) (B := B) (by norm_num) hB.le (fun _ _ _ => by simp) hMin
    (by simpa only [inv_one] using hRi) hFin
  constructor
  · intro ε hε
    filter_upwards [hprod ε hε] with j hj
    intro t ht k hk o z hz him
    rw [normalizedFrame_change_lenses C D E A.F j t k o z]
    simpa only [F,M,R,mul_one] using hj ((t,k),o,z) ⟨ht,hk,hz,him⟩
  · intro ε hε
    filter_upwards [hprodI ε hε] with j hj
    intro t ht k hk o z hz him
    rw [normalizedFrame_change_lenses C D E A.F j t k o z,Matrix.mul_inv_rev]
    simpa only [F,M,R,one_mul] using hj ((t,k),o,z) ⟨ht,hk,hz,him⟩

noncomputable def local_change_lenses {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U : Set ℂ}
    (A : Local P C δ D U) (E : Lenses) (hUi : U ∉ cobounded ℂ) (hmark : U ⊆ (marked C)ᶜ)
    (hRel : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C → ∀ ε > (0 : ℝ),
      ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖lensRatio C D E j t k o z-1‖ ≤ ε) : Local P C δ E U where
  open_set := A.open_set
  F := A.F
  M := A.M
  start := A.start
  unit := A.unit
  holomorphic := A.holomorphic
  exact := A.exact
  converse := A.converse
  marked_bound := by
    constructor
    · intro p hp
      have hm : (p.val : ℂ) ∈ marked C := by fin_cases p <;> simp [marked]
      exact False.elim (hmark hp hm)
    · exact fun hi => False.elim (hUi hi)
  model_unit := A.model_unit
  model_holo := A.model_holo
  model_type := A.model_type
  model_bounded := A.model_bounded
  model_continuous := A.model_continuous
  normalization := A.normalization
  model_normalization := A.model_normalization
  limit := fun K hK hKU => (local_lens_change_limits A E K hK hKU (hRel K hK hKU)).1
  inverse_limit := fun K hK hKU => (local_lens_change_limits A E K hK hKU (hRel K hK hKU)).2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

