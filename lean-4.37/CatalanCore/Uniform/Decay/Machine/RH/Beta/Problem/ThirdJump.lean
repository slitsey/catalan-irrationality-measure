module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.JumpFactor
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyBranches

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix Filter Topology

theorem jump_third (p : Tuple) (t k : ℂ) (x : ℝ) (z : ℂ) (v : Fin 4 → ℂ) :
    (v ᵥ* jump p t k x z) 2 = v 2 +
      (2 * Real.pi * Complex.I * ((1 - 1 / z) ^ p.h * z ^ (-p.C) / sq z)) *
      (if x < -1 then (-1 / 2) * z₂ z ^ (-p.g) * v 0 + (-1 / 2) * z₁ z ^ (-p.g) * v 1
        else if x < 1 then 0 else (-t / 4) * z₂ z ^ (-p.g) * v 0 + (-(t * k) / 4) * z₁ z ^ (-p.g) * v 1) := by
  classical
  unfold jump
  split_ifs <;> simp_all [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring_nf <;> linarith

theorem root_power_shift_int (z : ℂ) (hz : z ≠ 0) (g r : ℤ) :
    z ^ (r - g) = z ^ (-g) * z ^ r := by
  rw [← zpow_add₀ hz]
  congr 1
  omega

noncomputable def powerRowThree (p : Tuple) (t k : ℂ) (r : ℤ) (z : ℂ) : Fin 4 → ℂ :=
  ![z₂ z ^ r, z₁ z ^ r, rowCauchy p t k (r - p.g) z, 0]

theorem rowCauchy_jump_power {p : Tuple} (hp : p.Adm) (t k : ℂ) (r : ℤ)
    (hr : -1 ≤ r) (hr' : r ≤ (p.n : ℤ)) {x : ℝ} (hn : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → rowCauchy p t k (r - p.g) z = F z) ∧
      (z.im < 0 → (powerRowThree p t k r z ᵥ* jump p t k x z) 2 = F z) := by
  have he : -p.g - 1 ≤ r - p.g := by omega
  have he' : r - p.g ≤ (p.n : ℤ) - p.g := by omega
  by_cases hx : x < -1
  · obtain ⟨F, hF, hrel⟩ := rowCauchy_negative_jump hp t k (r - p.g) he he' hx
    refine ⟨F, hF, ?_⟩
    filter_upwards [complexRoot_neg_eq_near hx] with z hz
    constructor
    · exact (hrel z).1
    · intro hi
      have hz0 : z ≠ 0 := by intro hh; apply (ne_of_lt hi); simp [hh]
      have hroot : complexRoot (-z) = -sq z := by rw [hz, sq_eq_negativeSq_lower z hi]
      have hd := negativeBranchDensity_eq_jumpFactor hp (r - p.g) hz0 (sq_ne_zero_offReal (ne_of_lt hi)) hroot
      have hj : (powerRowThree p t k r z ᵥ* jump p t k x z) 2 =
          rowCauchy p t k (r - p.g) z + 2 * Real.pi * Complex.I * negativeBranchDensity p (r - p.g) z := by
        rw [jump_third, if_pos hx, hd, root_power_shift_int _ (z₂_ne_zero _) p.g r,
          root_power_shift_int _ (z₁_ne_zero _) p.g r]
        simp [powerRowThree] <;> ring
      exact hj.trans ((hrel z).2 hi)
  · have hxn : -1 < x := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hn)
    by_cases hx1 : x < 1
    · have hA := analyticAt_rowCauchy_real hp t k (r - p.g) he he' (abs_lt.mpr ⟨hxn, hx1⟩)
      refine ⟨rowCauchy p t k (r - p.g), hA, Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
      rw [jump_third, if_neg hx, if_pos hx1, mul_zero, add_zero]
      rfl
    · have hxp : 1 < x := lt_of_le_of_ne (le_of_not_gt hx1) (Ne.symm h1)
      obtain ⟨F, hF, hrel⟩ := rowCauchy_positive_jump hp t k (r - p.g) he he' hxp
      refine ⟨F, hF, ?_⟩
      filter_upwards [complexRoot_eq_sq_near hxp] with z hz
      constructor
      · exact (hrel z).1
      · intro hi
        have hz0 : z ≠ 0 := by intro hh; apply (ne_of_lt hi); simp [hh]
        have hd := branchDensity_eq_jumpFactor hp (r - p.g) (-t / 4) (-(t * k) / 4)
          hz0 (sq_ne_zero_offReal (ne_of_lt hi)) hz
        have hj : (powerRowThree p t k r z ᵥ* jump p t k x z) 2 =
            rowCauchy p t k (r - p.g) z + 2 * Real.pi * Complex.I * branchDensity p (r - p.g) (-t / 4) (-(t * k) / 4) z := by
          rw [jump_third, if_neg hx, if_neg hx1, hd, root_power_shift_int _ (z₂_ne_zero _) p.g r,
            root_power_shift_int _ (z₁_ne_zero _) p.g r]
          simp [powerRowThree] <;> ring
        exact hj.trans ((hrel z).2 hi)

#print axioms rowCauchy_jump_power

end CatalanCore.Uniform.Decay.Machine.RH.Beta
