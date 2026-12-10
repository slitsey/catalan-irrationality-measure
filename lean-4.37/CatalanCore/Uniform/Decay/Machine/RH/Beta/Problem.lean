module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.NormalizedRow
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.SingularRow
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Proof
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.Proof
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Proof

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 6, second half: the Riemann–Hilbert problem of a Beta determinant -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace Beta

/-- **Piece 6d.** If the determinant is zero, there is a nonzero row solution that vanishes at infinity. -/
theorem exists_row {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k = 0) : ∃ v, IsRow p t k 0 v ∧ ∃ z : ℂ, z.im ≠ 0 ∧ v z ≠ 0 := by
  exact exists_singular_row hp hD

#print axioms exists_row

/-- **Piece 6e.** Otherwise there is a matrix solution. -/
theorem exists_sol {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0) : ∃ Y, IsSol p t k Y := by
  exact exists_matrix_solution hp hD

#print axioms exists_sol

/-- **Piece 6f.** The effect of a step on the determinant. -/
theorem step_eq {p : Tuple} (hp : p.Adm) (m : Move) (hm : (m.step p).Adm) {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y)
    (hD : D p t k ≠ 0) : ∃ c : ℂ, Tendsto (Move.value p Y m) m.place (𝓝 c) ∧ ‖D (m.step p) t k‖ = Move.factor p m * ‖c‖ * ‖D p t k‖ := by
  exact Step.step_eq_proof hp m hm hY hD

#print axioms step_eq

/-- **Piece 6g.** The kernel, from the solution. -/
theorem kernel_eq {p : Tuple} (hp : p.Adm) {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) {ξ η : ℂ} (hξ : ξ.im ≠ 0)
    (hη : η.im ≠ 0) : (η - ξ) * kernel p t k ξ η =
      (4 * Real.pi * Complex.I)⁻¹ * ∑ i, (Y ξ)⁻¹ 3 i * (z₂ η ^ (-p.g) * Y η i 0 + z₁ η ^ (-p.g) * Y η i 1) := by
  exact Kernel.kernel_eq_proof hp hD hY hξ hη

#print axioms kernel_eq

/-- **Piece 6h.** The determinant is not zero in a disc. `γ` is the upper half of a loop round `0`; the lower half is its reflection. -/
theorem disc {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j) {t k d : ℂ} (hD : D (nominal P j) t k ≠ 0) (γ : ℝ → ℂ) (Λ : NNReal)
    (hγ : LipschitzWith Λ γ) (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1) (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im) (α β : ℂ → ℝ) (hβ : ∀ z, 0 < β z) (hβc : ContinuousOn β (loop γ))
    (hK : ∀ ξ ∈ loop γ, ∀ η ∈ loop γ, ‖kernel (nominal P j) t k ξ η‖ ≤ α ξ * β η)
    (hd : ∃ r < (1 : ℝ), ∀ ξ ∈ loop γ, ‖d‖ * (2 * Λ) * (α ξ * β ξ * ‖density (nominal P j) ξ‖) ≤ r) :
    E P j t k d ≠ 0 := by
  exact DiscProof.disc_proof hP hj hD γ Λ hγ h0 h1 hi α β hβ hβc hK hd

#print axioms disc

end Beta

end CatalanCore.Uniform.Decay.Machine.RH


