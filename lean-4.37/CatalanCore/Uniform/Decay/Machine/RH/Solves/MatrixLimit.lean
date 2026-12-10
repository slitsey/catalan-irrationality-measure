module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Bounds

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

/-- A limit of invertible matrices remains invertible when their inverse norms stay bounded. -/
theorem isUnit_of_tendsto_bounded_inverse {α : Type} {l : Filter α} [NeBot l] {m : ℕ}
    {A : α → Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin m) (Fin m) ℂ} {R : ℝ}
    (hlim : Tendsto A l (𝓝 B)) (hunit : ∀ᶠ a in l, IsUnit (A a))
    (hbound : ∀ᶠ a in l, ‖(A a)⁻¹‖ ≤ R) : IsUnit B := by
  have hker : ∀ v : Fin m → ℂ, v ᵥ* B = 0 → v = 0 := by
    intro v hv
    have hcont : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => v ᵥ* M) := by
      fun_prop
    have ht : Tendsto (fun a => (m : ℝ) * ‖v ᵥ* A a‖ * R) l (𝓝 0) := by
      simpa [hv] using (((hcont.tendsto B).comp hlim).norm.const_mul (m : ℝ)).mul_const R
    have he : ∀ᶠ a in l, ‖v‖ ≤ (m : ℝ) * ‖v ᵥ* A a‖ * R := by
      filter_upwards [hunit, hbound] with a ha hb
      have hre : (v ᵥ* A a) ᵥ* (A a)⁻¹ = v := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha)]
        simp
      calc
        ‖v‖ = ‖(v ᵥ* A a) ᵥ* (A a)⁻¹‖ := by rw [hre]
        _ ≤ (m : ℝ) * ‖v ᵥ* A a‖ * ‖(A a)⁻¹‖ := LimitProof.norm_vecMul_le _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto ht he) (norm_nonneg _))
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro v w heq
  apply sub_eq_zero.mp
  apply hker
  simp [Matrix.sub_vecMul, heq]

#print axioms isUnit_of_tendsto_bounded_inverse

end CatalanCore.Uniform.Decay.Machine.RH.Solves
