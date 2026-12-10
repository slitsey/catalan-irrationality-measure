module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Stability
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.MatrixLift

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- Transfer the compact transition theorem back to physical rows and matrices. -/
theorem bounds_of_local_charts {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) (D : Lenses) (hD : D.Adapted C δ)
    (X : Charts P C δ D) (hregular : Regular C θ L) : ChartBounds X θ L := by
  classical
  obtain ⟨B, hB⟩ := X.eventual_stability hregular
  have hstart : ∀ᶠ n : ℕ in atTop, ∀ i, (X.chart i).start ≤ n := by
    rw [Filter.eventually_all]
    exact fun i => eventually_ge_atTop (X.chart i).start
  refine ⟨B, ?_⟩
  filter_upwards [hB, hstart] with n hn hnstart
  intro φ hφ k hk o
  have ht : ‖Complex.exp (φ * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  obtain ⟨Q, hQ⟩ := X.true_transition n hnstart ht hk o
  obtain ⟨hzero, hmatrix⟩ := hn φ hφ k hk o Q hQ
  constructor
  · intro v hv z him
    obtain ⟨h, hh, he⟩ := X.row_lift hnstart ht hk o hv Q hQ
    have hh0 : Q.IsRow 0 h := by simpa only [Matrix.zero_vecMul] using hh
    obtain ⟨i, hzi⟩ := X.cover.covers z
    have hu := (X.chart i).unit n (hnstart i) _ ht k hk o z (X.U_subset_large i hzi) him
    apply Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_nonsing_inv_iff).mpr hu)
    dsimp only
    rw [Matrix.zero_vecMul, ← he i z hzi him, hzero h hh0 i z hzi]
  · intro Y hY i z hzV him
    obtain ⟨H, hH, he⟩ := X.matrix_lift hnstart ht hk o hY Q hQ
    have hb := hmatrix H hH i z hzV
    rw [he i z (X.V_subset i hzV) him] at hb
    exact hb
#print axioms bounds_of_local_charts
end Solves
end CatalanCore.Uniform.Decay.Machine.RH


