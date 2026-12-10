module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveFrames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelUniformContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelType

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def leftConstant {P : Parameters} (C : Curve P) (j : ℕ) : Mat :=
  let σ : ℂ := (-1 : ℂ) ^ (Beta.nominal P j).g
  Matrix.diagonal (![σ * (gapPhase C j)⁻¹, σ, σ * (gapPhase C j)⁻¹, 1] : Fin 4 → ℂ)

theorem leftConstant_unit {P : Parameters} (C : Curve P) (j : ℕ) : IsUnit (leftConstant C j) := by
  have hσ := zpow_ne_zero (Beta.nominal P j).g (by norm_num : (-1 : ℂ) ≠ 0)
  have hk : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  rw [leftConstant, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [isUnit_iff_ne_zero, hσ, hk]

noncomputable def CurveData.actualFrame {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (j : ℕ) (_t _k : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  X.frame (Beta.tuple P j o) (P.n0 * j : ℝ) (leftConstant C j) z

noncomputable def CurveData.limitingModel {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (κ _t : ℂ) (o : Offset P) (parity : Fin 2) (z : ℂ) : Mat :=
  physicalModel (offset P o) (sign P o parity) κ X.H z

theorem size_ne_zero {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 1 ≤ j) :
    ((P.n0 * j : ℝ) : ℂ) ≠ 0 := by
  have hp : 0 < P.n0 * j := Nat.mul_pos hP.1 (by omega)
  exact_mod_cast ne_of_gt hp

theorem CurveData.actual_frame_unit {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) {j : ℕ} (hj : 1 ≤ j)
    (t k : ℂ) (o : Offset P) {z : ℂ} (hz : z ∈ X.U) (him : z.im ≠ 0) :
    IsUnit (X.actualFrame j t k o z) := by
  have he : z ≠ -1 := by intro he; simpa [he] using him
  exact (X.frame_exact (Beta.tuple P j o) t k (size_ne_zero hP hj) (leftConstant_unit C j)).unit
    z ⟨hz, by simpa using he⟩ him

theorem CurveData.actual_frame_holomorphic {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) {j : ℕ} (hj : 1 ≤ j) (t k : ℂ) (o : Offset P) :
    DifferentiableOn ℂ (X.actualFrame j t k o) {z | z ∈ X.U ∧ z.im ≠ 0} := by
  apply (X.frame_exact (Beta.tuple P j o) t k (size_ne_zero hP hj) (leftConstant_unit C j)).holo.mono
  intro z hz
  refine ⟨⟨hz.1, ?_⟩, hz.2⟩
  intro he
  have hh : z = -1 := by simpa using he
  simpa [hh] using hz.2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
