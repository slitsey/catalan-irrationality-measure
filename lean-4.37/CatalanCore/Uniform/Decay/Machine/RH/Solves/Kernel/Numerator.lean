module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Incoming
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Outgoing
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Pairing
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.RootFactor
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Existence

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric Matrix
open scoped Matrix.Norms.Operator

theorem ordinary_of_not_marked {P : Parameters} (C : Curve P) {z : ℂ} (hz : z ∉ marked C) :
    z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
  constructor
  · intro h; exact hz (by simp [h, marked])
  constructor <;> intro h <;> exact hz (by simp [h, marked])

/-- Uniform two-point numerator estimate on a compact set away from the marked points. -/
theorem numerator_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L : ℝ} (hδ : 0 < δ) {D : Lenses} (hD : D.Adapted C δ)
    (X : Charts P C δ D) (hX : ChartBounds X θ L)
    {K : Set ℂ} (hK : IsCompact K) (hKm : K ⊆ (marked C)ᶜ) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) →
      Beta.D (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
      ∀ ξ ∈ K, ξ.im ≠ 0 → ∀ η ∈ K, η.im ≠ 0 →
        ‖(η - ξ) * Beta.kernel (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k ξ η‖ ≤
          A * Real.exp (rowRate C ξ * j) * Real.exp (columnRate C η * j) := by
  obtain ⟨B, hB, hnorm⟩ := normalized_solution_bounds X hX K hK hKm
  obtain ⟨M, hM, hroot⟩ := compact_sq_norm_bound hK
  let S := ‖(4 * Real.pi * Complex.I)⁻¹‖
  let T := 2 + 3 / Real.pi * M
  let A := S * 4 * B ^ 2 * T
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨A, by dsimp [A, S]; positivity, ?_⟩
  filter_upwards [hnorm, nominal_solutions_from_bounds hP X hX] with j hj hsol
  intro φ hφ k hk
  obtain ⟨hp, hD0, Y, hY⟩ := hsol φ hφ k hk
  have hYtuple : Beta.IsSol (Beta.tuple P j (zeroOffset P)) (Complex.exp (φ * Complex.I)) k Y := by
    simpa [zeroOffset, Beta.tuple] using hY
  have ht : ‖Complex.exp (φ * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  have hk1 : ‖k‖ ≤ 1 := hk.trans (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
  refine ⟨hD0, ?_⟩
  intro ξ hξ hξim η hη hηim
  have hξo := ordinary_of_not_marked C (hKm hξ)
  have hηo := ordinary_of_not_marked C (hKm hη)
  let t := Complex.exp (φ * Complex.I)
  let Lξ := lensMatrix P D j t k (zeroOffset P) ξ
  let Lη := lensMatrix P D j t k (zeroOffset P) η
  let Oξ := outer C j ξ
  let Oη := outer C j η
  let d : Fin 4 → ℂ := ![Beta.z₂ η ^ (-(Beta.nominal P j).g), Beta.z₁ η ^ (-(Beta.nominal P j).g), 0, 0]
  let Zξ := outerConstant C j * Y ξ * Lξ * Oξ⁻¹
  let Zη := outerConstant C j * Y η * Lη * Oη⁻¹
  have hnξ := hj φ hφ k hk (zeroOffset P) Y hYtuple ξ hξ hξim
  have hnη := hj φ hφ k hk (zeroOffset P) Y hYtuple η hη hηim
  have hrow : ‖(Lξ * Oξ⁻¹) 3‖ ≤ Real.exp (rowRate C ξ * j) :=
    outgoing_row_bound hP C hD j t k hξo.1 hξo.2.1
  have hcol : ‖(Oη * Lη⁻¹) *ᵥ d‖ ≤ T * Real.exp (columnRate C η * j) := by
    have hh := incoming_vector_bound hP C hD j ht hk1 hηo.1 hηo.2.1
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    dsimp [T]
    gcongr
    exact hroot η hη
  have hpair := transfer_pairing_bound ((Lξ * Oξ⁻¹) 3) ((Oη * Lη⁻¹) *ᵥ d) Zξ Zη hB.le hnξ.2 hnη.1
  have hid := normalized_transfer_pairing (outerConstant C j) (Y ξ) (Y η) Lξ Lη Oξ Oη d
    (outerConstant_unit C j) (lensMatrix_unit P D j t k (zeroOffset P) ξ)
    (lensMatrix_unit P D j t k (zeroOffset P) η) (outer_unit C j ξ) (outer_unit C j η)
  rw [kernel_numerator_transfer hp hY hD0 hξim hηim, hid, norm_mul]
  calc
    _ ≤ S * (4 * ‖(Lξ * Oξ⁻¹) 3‖ * B ^ 2 * ‖(Oη * Lη⁻¹) *ᵥ d‖) :=
      mul_le_mul_of_nonneg_left hpair (norm_nonneg _)
    _ ≤ S * (4 * Real.exp (rowRate C ξ * j) * B ^ 2 * (T * Real.exp (columnRate C η * j))) := by
      gcongr
    _ = A * Real.exp (rowRate C ξ * j) * Real.exp (columnRate C η * j) := by dsimp [A]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

