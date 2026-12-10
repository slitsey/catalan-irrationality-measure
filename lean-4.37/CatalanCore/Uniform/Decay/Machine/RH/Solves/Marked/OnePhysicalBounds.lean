module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneDensityBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneTupleDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneScalarBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGeometryBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def onePhysicalTriangle (p : Beta.Tuple) (t k z : ℂ) : Mat :=
  oneLogFrame (oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 0)
    (oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 1)
    (oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 2)
    (oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 3)
    (zeroPolynomial p.b.toNat p.q.toNat z)
    (Complex.log (z - 1)) (Complex.log (1 - z)) (Beta.sq z) (Beta.cutSq z)

theorem one_power_extract {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) {n a : ℕ} (hn : a ≤ n) :
    r ^ n ≤ R ^ (n - a) * r ^ a := by
  have he : n = (n - a) + a := by omega
  calc
    _ = r ^ (n - a) * r ^ a := by conv_lhs => rw [he, pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hR _) (pow_nonneg hr _)

theorem one_physical_triangle_bound {P : Parameters} {R K : ℝ}
    (hR : 0 ≤ R) (hRq : R ≤ 1 / 4) (hK : 0 ≤ K)
    (hlog : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w‖ * ‖Complex.log w‖ ≤ K)
    {j : ℕ} {o : Offset P} (hH : 3 ≤ (Beta.tuple P j o).h.toNat)
    (hQ : 2 ≤ (Beta.tuple P j o).q.toNat) {t k z : ℂ}
    (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ 1) (hz : ‖z - 1‖ ≤ R) :
    ‖onePhysicalTriangle (Beta.tuple P j o) t k z - 1‖ ≤
      oneLogError K (oneRowScale P R j o) (oneColumnScale P R j o) * ‖z - 1‖ ∧
    ‖(onePhysicalTriangle (Beta.tuple P j o) t k z)⁻¹ - 1‖ ≤
      oneLogError K (oneRowScale P R j o) (oneColumnScale P R j o) * ‖z - 1‖ := by
  let p := Beta.tuple P j o
  change 3 ≤ p.h.toNat at hH
  change 2 ≤ p.q.toNat at hQ
  have hg := one_disc_geometry (hz.trans hRq)
  have hr1 : ‖z - 1‖ ≤ 1 := by linarith
  have hA (a : Fin 4) : ‖oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z a‖ ≤
      oneRowScale P R j o * ‖z - 1‖ ^ 2 := by
    have hb := oneCoefficients_norm_le (G := p.g.toNat) (N := (p.C + p.h).toNat) (by omega : 1 ≤ p.h.toNat) ht hk hg.1 hg.2.1 hg.2.2.2.1 hg.2.2.1 hr1 a
    have hp := one_power_extract (norm_nonneg (z - 1)) hz (by omega : 2 ≤ p.h.toNat - 1)
    calc
      _ ≤ _ := hb
      _ ≤ (2 * (Real.pi + 1) * (2 : ℝ) ^ (p.C + p.h).toNat * (3 : ℝ) ^ p.g.toNat) *
          (R ^ (p.h.toNat - 1 - 2) * ‖z - 1‖ ^ 2) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by simp only [Nat.sub_sub]; dsimp [oneRowScale, p]; ring
  have hf : ‖zeroPolynomial p.b.toNat p.q.toNat z‖ ≤ oneColumnScale P R j o * ‖z - 1‖ ^ 2 := by
    have hn : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev _ _
    have hp := one_power_extract (norm_nonneg (z - 1)) hz hQ
    calc
      _ = ‖z‖ ^ p.b.toNat * ‖z - 1‖ ^ p.q.toNat := by simp only [zeroPolynomial, norm_mul, norm_pow, hn]
      _ ≤ (2 : ℝ) ^ p.b.toNat * (R ^ (p.q.toNat - 2) * ‖z - 1‖ ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg.2.1 _) hp (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = _ := by dsimp [oneColumnScale, p]; ring
  have hlogR : ‖z - 1‖ * ‖Complex.log (1 - z)‖ ≤ K := by
    simpa only [norm_sub_rev (1 : ℂ) z] using hlog (1 - z) (by simpa only [norm_sub_rev (1 : ℂ) z] using hr1)
  exact oneLogFrame_weighted_bounds (norm_nonneg _) hr1 (one_row_scale_nonneg P hR j o)
    (one_column_scale_nonneg P hR j o) hK (hA 0) (hA 1) (hA 2) (hA 3) hf
    (hlog (z - 1) hr1) hlogR (hg.2.2.2.2.1.trans (by norm_num))
    (hg.2.2.2.2.2.trans (by norm_num))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
