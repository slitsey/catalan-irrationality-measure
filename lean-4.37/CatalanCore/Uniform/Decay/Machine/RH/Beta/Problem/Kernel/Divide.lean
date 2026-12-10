module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.RowCombination
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open Matrix Filter Topology Set Bornology

theorem dslope_eq_inv_smul {v : ℂ → Fin 4 → ℂ} {ξ z : ℂ} (hv : v ξ = 0) (hz : z ≠ ξ) :
    dslope v ξ z = (z-ξ)⁻¹ • v z := by
  rw [dslope_of_ne _ hz, slope_def_module, hv, sub_zero]

theorem reciprocal_local_bound {ξ : ℂ} (hξ : ξ.im ≠ 0) (c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 (c : ℂ), z ≠ ξ ∧ ‖(z-ξ)⁻¹‖ ≤ B := by
  have hc : (c : ℂ) ≠ ξ := by
    intro he
    apply hξ
    rw [← he]
    simp
  have hh : ContinuousAt (fun z : ℂ => ‖(z-ξ)⁻¹‖) (c : ℂ) :=
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hc)).norm
  refine ⟨‖((c : ℂ)-ξ)⁻¹‖+1, by positivity, ?_⟩
  have hb := hh.eventually (isOpen_Iio.eventually_mem (lt_add_one ‖((c : ℂ)-ξ)⁻¹‖))
  filter_upwards [hb, isOpen_ne.mem_nhds hc] with z hz hne
  exact ⟨hne,hz.le⟩

theorem dslope_regular_bound {v : ℂ → Fin 4 → ℂ} {ξ : ℂ} (hξ : ξ.im ≠ 0) (hv : v ξ = 0)
    (c : ℝ) (hc : ∃ C : ℝ, ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → ‖v z‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → ‖dslope v ξ z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨B,hB,hbound⟩ := reciprocal_local_bound hξ c
  refine ⟨B*C, ?_⟩
  filter_upwards [hC,hbound] with z hz hb hi
  rw [dslope_eq_inv_smul hv hb.1, norm_smul]
  exact mul_le_mul hb.2 (hz hi) (norm_nonneg _) hB

theorem localRow_dslope {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {ξ : ℂ} (hξ : ξ.im ≠ 0) (hzero : v ξ = 0) :
    IsLocalRow p t k (dslope v ξ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (((hv.holo.analyticAt (isOpen_offReal.mem_nhds hz)).dslope ξ).differentiableAt).differentiableWithinAt
  · intro c hn h0 h1
    obtain ⟨F,hF,hrel⟩ := hv.jump c hn h0 h1
    have hc : (c : ℂ) ≠ ξ := by intro he; apply hξ; rw [← he]; simp
    refine ⟨fun z => (z-ξ)⁻¹ • F z,
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hc)).smul hF, ?_⟩
    filter_upwards [hrel,isOpen_ne.mem_nhds hc] with z hz hne
    constructor
    · intro hi
      rw [dslope_eq_inv_smul hzero hne, hz.1 hi]
    · intro hi
      rw [dslope_eq_inv_smul hzero hne, Matrix.smul_vecMul, hz.2 hi]
  · simpa only [Complex.ofReal_zero] using dslope_regular_bound hξ hzero 0 hv.zero
  · simpa only [Complex.ofReal_one] using dslope_regular_bound hξ hzero 1 hv.one
  · obtain ⟨C,hC⟩ := hv.neg_one
    obtain ⟨B,hB,hbound⟩ := reciprocal_local_bound hξ (-1)
    refine ⟨B*C, ?_⟩
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at hbound
    filter_upwards [hC,hbound] with z hz hb hi
    obtain ⟨h0,h1,h2,h3⟩ := hz hi
    rw [dslope_eq_inv_smul hzero hb.1]
    have he (i : Fin 4) : ‖((z-ξ)⁻¹ • v z) i‖ = ‖(z-ξ)⁻¹‖ * ‖v z i‖ := by
      change ‖(z-ξ)⁻¹ * v z i‖ = _
      exact norm_mul _ _
    simp only [he]
    refine ⟨mul_le_mul hb.2 h0 (norm_nonneg _) hB,
      mul_le_mul hb.2 h1 (norm_nonneg _) hB, ?_,
      mul_le_mul hb.2 h3 (norm_nonneg _) hB⟩
    calc
      _ ≤ B*(C*‖z+1‖^(-1/2 : ℝ)) := mul_le_mul hb.2 h2 (norm_nonneg _) hB
      _ = _ := by ring

theorem row_dslope_zero {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {ξ : ℂ} (hξ : ξ.im ≠ 0) (hzero : v ξ = 0) :
    IsRow p t k 0 (dslope v ξ) := by
  have hl := localRow_dslope hv hξ hzero
  refine ⟨hl.holo,hl.jump,hl.zero,hl.one,hl.neg_one,?_⟩
  have hi := (tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded ξ)).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  have ht := hi.smul hv.infty
  simp only [zero_smul] at ht
  apply ht.congr'
  have hb := (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (‖ξ‖+1))).filter_mono
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  filter_upwards [hb] with z hz
  have hne : z ≠ ξ := by intro he; subst z; linarith
  rw [dslope_eq_inv_smul hzero hne]
  funext i
  fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_div_assoc] <;> ring

#print axioms row_dslope_zero
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

