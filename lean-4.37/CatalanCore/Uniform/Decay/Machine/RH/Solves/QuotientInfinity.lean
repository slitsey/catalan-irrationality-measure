module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ActualRows
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Quotient

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

noncomputable def physicalPowers (p : Beta.Tuple) (z : ℂ) : Mat :=
  Matrix.diagonal (![z ^ (-(p.n : ℤ)), z⁻¹, 1, z ^ (p.n : ℤ)] : Fin 4 → ℂ)

theorem physicalPowers_unit (p : Beta.Tuple) {z : ℂ} (hz : z ≠ 0) : IsUnit (physicalPowers p z) := by
  rw [physicalPowers, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [isUnit_iff_ne_zero, hz]

theorem row_physicalPowers (p : Beta.Tuple) (v : Fin 4 → ℂ) (z : ℂ) :
    v ᵥ* physicalPowers p z = ![v 0 / z ^ p.n, v 1 / z, v 2, v 3 * z ^ p.n] := by
  ext a
  fin_cases a <;> simp [physicalPowers, Matrix.vecMul_diagonal, _root_.zpow_neg, div_eq_mul_inv]

/-- The raw quotient has its prescribed constant at infinity before real-axis extension. -/
theorem Local.quotient_infty {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U : Set ℂ}
    (A : Local P C δ D U) (hU : U ∈ cobounded ℂ) {n : ℕ} (hn : A.start ≤ n)
    {t k : ℂ} (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ Real.exp (-δ * n)) (o : Offset P)
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : Beta.IsRow (Beta.tuple P n o) t k a v) :
    Tendsto (fun z => v z ᵥ* (A.F n t k o z)⁻¹)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (a ᵥ* (outerConstant C n)⁻¹)) := by
  let p := Beta.tuple P n o
  have hF : Tendsto (fun z => A.F n t k o z * physicalPowers p z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (outerConstant C n)) :=
    A.normalization hU n hn t ht k hk o
  have hi : ContinuousAt (fun M : Mat => M⁻¹) (outerConstant C n) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_ne_zero).mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (outerConstant_unit C n)))
  have hFi := hi.tendsto.comp hF
  have hvi : Tendsto (fun z => v z ᵥ* physicalPowers p z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 a) := by
    simpa only [row_physicalPowers] using hv.infty
  have hvec : Continuous (fun p : (Fin 4 → ℂ) × Mat => p.1 ᵥ* p.2) :=
    continuous_fst.matrix_vecMul continuous_snd
  have hprod := hvec.continuousAt.tendsto.comp (hvi.prodMk_nhds hFi)
  apply hprod.congr'
  have hz0 : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}, z ≠ 0 :=
    (LimitProof.eventually_ne_cobounded 0).filter_mono inf_le_left
  filter_upwards [hz0] with z hz
  change (v z ᵥ* physicalPowers p z) ᵥ* (A.F n t k o z * physicalPowers p z)⁻¹ =
    v z ᵥ* (A.F n t k o z)⁻¹
  rw [Matrix.mul_inv_rev, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (physicalPowers_unit p hz)), Matrix.one_mul]

end Solves
end CatalanCore.Uniform.Decay.Machine.RH



