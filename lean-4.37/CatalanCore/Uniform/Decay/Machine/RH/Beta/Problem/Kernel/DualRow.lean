module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.DualGrowth
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.Invertible

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def dualNormalization {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) : Fin 4 → ℂ :=
  ![topBranchLimit x, (branchPolynomial x).eval 0, C-massPairing t k x,
    -((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∫ s in Icc (0 : ℝ) 1, dualDensity t k x ξ C s * (s : ℂ)^(p.n-1))]

theorem dualRow_fourth_limit {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ)
    (hm : ∀ c < p.n-1, (∫ s in Icc (0 : ℝ) 1, dualDensity t k x ξ C s * (s : ℂ)^c) = 0) :
    Tendsto (fun z : ℂ => dualRow t k x ξ C z 3 * z^p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (-((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∫ s in Icc (0 : ℝ) 1, dualDensity t k x ξ C s * (s : ℂ)^(p.n-1)))) := by
  have ht := tendsto_pow_mul_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_dualDensity hp t k x ξ C) source_interval_bound (p.n-1) hm
  have hn : p.n-1+1=p.n := by have hh := hp.1; omega
  rw [hn] at ht
  have hh := (ht.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  simp only [mul_neg] at hh
  apply hh.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [dualDensity_cauchy hp t k x ξ C hz]
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp
  <;> ring

theorem isRow_dualRow {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ)
    (hm : ∀ c < p.n-1, (∫ s in Icc (0 : ℝ) 1, dualDensity t k x ξ C s * (s : ℂ)^c) = 0) :
    IsRow p t k (dualNormalization t k x ξ C) (dualRow t k x ξ C) := by
  have hl := dualRow_local hp t k x ξ C
  refine ⟨hl.holo,hl.jump,hl.zero,hl.one,hl.neg_one,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · change Tendsto (fun z : ℂ => dualRow t k x ξ C z 0/z^p.n) _ (𝓝 (topBranchLimit x))
    have hf : (fun z : ℂ => dualRow t k x ξ C z 0/z^p.n) =
        (fun z : ℂ => (z-ξ)*(branchPolynomial x).eval (z₂ z)/z^p.n) := by
      funext z
      rw [(dualRow_first t k x ξ C z).1]
    rw [hf]
    exact affine_first_limit hp.1 x ξ
  · change Tendsto (fun z : ℂ => dualRow t k x ξ C z 1/z) _ (𝓝 ((branchPolynomial x).eval 0))
    have hf : (fun z : ℂ => dualRow t k x ξ C z 1/z) =
        (fun z : ℂ => (z-ξ)*(branchPolynomial x).eval (z₁ z)/z) := by
      funext z
      rw [(dualRow_first t k x ξ C z).2]
    rw [hf]
    exact affine_second_limit x ξ
  · exact dualRow_third_limit hp t k x ξ C
  · exact dualRow_fourth_limit hp t k x ξ C hm

#print axioms isRow_dualRow
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
