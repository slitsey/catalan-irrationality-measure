module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneDensity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneLogJumps
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneLogLimits
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGeometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGaugeExtension
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroPhysical

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def onePhysicalRaw (p : Beta.Tuple) (t k : ℂ) : ℂ → Mat :=
  oneLogRaw (fun z => oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 0)
    (fun z => oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 1)
    (fun z => oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 2)
    (fun z => oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 3)
    (zeroPolynomial p.b.toNat p.q.toNat)

theorem one_physical_frame {P : Parameters} (C : Curve P) {p : Beta.Tuple} (hp : p.Adm)
    (t k : ℂ) {ρ : ℝ} (hL : ρ < 1 - C.s₂) (hR : ρ < C.m₁ - 1) :
    OneFrame (ball (1 : ℂ) ρ) p t k (onePhysicalRaw p t k) := by
  have hreg := one_ball_regular (one_radius_lt_one C.toEnds hL)
  obtain ⟨hn, hg, hgn, hb, hq, hh, hC⟩ := hp
  have hH : 0 < p.h.toNat := by omega
  have hQ : 0 < p.q.toNat := by omega
  let A : Fin 4 → ℂ → ℂ := fun a z => oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z a
  let f : ℂ → ℂ := zeroPolynomial p.b.toNat p.q.toNat
  let T : ℂ → Mat := fun z => oneLogFrame (A 0 z) (A 1 z) (A 2 z) (A 3 z) (f z)
    (Complex.log (z - 1)) (Complex.log (1 - z)) (Beta.sq z) (Beta.cutSq z)
  have hA (a : Fin 4) : AnalyticAt ℂ (A a) 1 := oneCoefficients_analytic _ _ _ t k (by norm_num) (by norm_num) a
  have hf : AnalyticAt ℂ f 1 := zeroPolynomial_analytic _ _ _
  have hA0 : A 0 1 = 0 := by simp [A, oneCoefficients, oneScale, zero_pow hH.ne']
  have hA2 : A 2 1 = 0 := by simp [A, oneCoefficients, oneScale, zero_pow hH.ne']
  have hf0 : f 1 = 0 := by simp [f, zeroPolynomial, zero_pow hQ.ne']
  have hT : Tendsto T (𝓝 (1 : ℂ)) (𝓝 1) ∧ Tendsto (fun z => (T z)⁻¹) (𝓝 (1 : ℂ)) (𝓝 1) :=
    oneLogFrame_tendsto (hA 0) (hA 1) (hA 2) (hA 3) hf hA0 hA2 hf0
  have hTN : ∀ᶠ z in 𝓝 (1 : ℂ), ‖T z‖ < 2 :=
    hT.1.norm.eventually (Iio_mem_nhds (by norm_num : ‖(1 : Mat)‖ < (2 : ℝ)))
  have hTI : ∀ᶠ z in 𝓝 (1 : ℂ), ‖(T z)⁻¹‖ < 2 :=
    hT.2.norm.eventually (Iio_mem_nhds (by norm_num : ‖(1 : Mat)‖ < (2 : ℝ)))
  constructor
  · exact isOpen_ball
  · exact hreg
  · intro z hz him
    exact oneLogRaw_unit _ _ _ _ _ him
  · intro z hz
    have hz0 : z ≠ 0 := by intro h; simpa [h] using hz.2
    have hzm : z ≠ -1 := by intro h; simpa [h] using hz.2
    exact (oneLogRaw_analytic hz.2
      (oneCoefficients_analytic _ _ _ t k hz0 hzm 0)
      (oneCoefficients_analytic _ _ _ t k hz0 hzm 1)
      (oneCoefficients_analytic _ _ _ t k hz0 hzm 2)
      (oneCoefficients_analytic _ _ _ t k hz0 hzm 3)
      (zeroPolynomial_analytic _ _ z)).differentiableAt.differentiableWithinAt
  · intro x hx hx1
    obtain ⟨I, hI, hIx⟩ := one_real_interval C.toEnds hL hR hx hx1
    have hxm : x ≠ -1 := by intro h; apply hreg.1; simpa [h] using hx
    have hx0 : x ≠ 0 := by intro h; apply hreg.2; simpa [h] using hx
    have hx0C : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    have hxmC : (x : ℂ) ≠ -1 := by exact_mod_cast hxm
    obtain ⟨G, hG, hGu, he⟩ := oneLogRaw_germ C I hI hIx hxm hx0 hx1 p t k
      (A 0) (A 1) (A 2) (A 3) f
      (oneCoefficients_analytic _ _ _ t k hx0C hxmC 0)
      (oneCoefficients_analytic _ _ _ t k hx0C hxmC 1)
      (oneCoefficients_analytic _ _ _ t k hx0C hxmC 2)
      (oneCoefficients_analytic _ _ _ t k hx0C hxmC 3)
      (zeroPolynomial_analytic _ _ x)
      (zeroPolynomial_eq_zpow p.b p.q (by omega) (by omega))
      (fun z hz => one_physical_row_densities p ⟨hn,hg,hgn,hb,hq,hh,hC⟩ t k hz)
    exact ⟨G, hG, hGu, Eventually.of_forall he⟩
  · intro _
    refine ⟨8, ?_⟩
    filter_upwards [hTN, oneModel_bounded_near_one] with z hzT hzB him
    change ‖T z * oneBase (Beta.sq z)‖ ≤ 8
    have hbN : ‖oneBase (Beta.sq z)‖ ≤ 4 := by
      simpa only [oneModel_one] using hzB 1 (by norm_num : ‖(1 : ℂ)‖ = 1)
    exact (norm_mul_le _ _).trans ((mul_le_mul hzT.le hbN (norm_nonneg _) (by norm_num)).trans (by norm_num))
  · intro _ ε hε
    filter_upwards [hTI, oneModel_inverse_subpole (ε / 2) (by linarith)] with z hzT hzB him
    have hbN : ‖(z - 1) • (oneBase (Beta.sq z))⁻¹‖ ≤ ε / 2 := by
      simpa only [oneModel_one] using hzB him 1 (by norm_num : ‖(1 : ℂ)‖ = 1)
    change ‖(z - 1) • (T z * oneBase (Beta.sq z))⁻¹‖ ≤ ε
    rw [Matrix.mul_inv_rev, ← Matrix.smul_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul hbN hzT.le (norm_nonneg _) (by linarith)).trans (by ring_nf; exact le_rfl))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
