module

public import CatalanCore.Uniform.Decay.Machine.CauchyRep
public import Mathlib.Topology.Order.Lattice

@[expose] public section
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.LownerField
open MeasureTheory Set Filter Topology

/-- Real signed density; positivity is supplied by the positive and negative parts of its measure. -/
def SignedRealDensity (h : ℂ → ℂ) : Prop := ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (h (t : ℂ)).im = 0

 theorem cauchy_leg_positive_part (L : AnalyticLeg) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h L.W) (z : ℂ) :
    cauchyTransform (legMeasure L h) z =
      ∫ t in Icc (0 : ℝ) 1, max (h (t : ℂ)).re 0 • (z - L.γ (t : ℂ))⁻¹ := by
  unfold cauchyTransform legMeasure
  have hmeas : Measurable (fun s : ℂ => (z - s)⁻¹) := (measurable_const.sub measurable_id).inv
  rw [integral_map (legMeasure_aemeasurable L hh) hmeas.aestronglyMeasurable]
  have hc : ContinuousOn (fun t : ℝ => (h (t : ℂ)).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hh.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht))
  rw [integral_withDensity_eq_integral_toReal_smul₀
    ((hc.aemeasurable measurableSet_Icc).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change (ENNReal.ofReal (h (t : ℂ)).re).toReal • (z - L.γ (t : ℂ))⁻¹ =
      max (h (t : ℂ)).re 0 • (z - L.γ (t : ℂ))⁻¹
    by_cases ht : 0 ≤ (h (t : ℂ)).re
    · rw [ENNReal.toReal_ofReal ht, max_eq_left ht]
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ht), ENNReal.toReal_zero,
        max_eq_right (le_of_not_ge ht)]

 theorem signed_leg_transform (L : AnalyticLeg) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h L.W) (hr : SignedRealDensity h) {z : ℂ} (hz : z ∉ L.range) :
    cauchyTransform (legMeasure L h) z - cauchyTransform (legMeasure L (fun w => -h w)) z =
      legTransform L h z := by
  have hc : ContinuousOn (fun t : ℝ => (h (t : ℂ)).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hh.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht))
  have hγ : ContinuousOn (fun t : ℝ => L.γ (t : ℂ)) (Icc (0 : ℝ) 1) :=
    L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have hk : ContinuousOn (fun t : ℝ => (z - L.γ (t : ℂ))⁻¹) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub hγ).inv₀ (fun t ht => sub_ne_zero.mpr (fun he => hz ⟨t, ht, he.symm⟩))
  have hp : IntegrableOn (fun t : ℝ => max (h (t : ℂ)).re 0 • (z - L.γ (t : ℂ))⁻¹) (Icc (0 : ℝ) 1) :=
    ((hc.sup continuousOn_const).smul hk).integrableOn_compact isCompact_Icc
  have hm : IntegrableOn (fun t : ℝ => max (-(h (t : ℂ)).re) 0 • (z - L.γ (t : ℂ))⁻¹) (Icc (0 : ℝ) 1) :=
    ((hc.neg.sup continuousOn_const).smul hk).integrableOn_compact isCompact_Icc
  rw [cauchy_leg_positive_part L hh z, cauchy_leg_positive_part L (h := fun w => -h w) hh.neg z]
  simp only [Complex.neg_re]
  rw [← integral_sub hp hm]
  unfold legTransform kern
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have he : max (h (t : ℂ)).re 0 - max (-(h (t : ℂ)).re) 0 = (h (t : ℂ)).re := by
    by_cases ha : 0 ≤ (h (t : ℂ)).re
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
      ring
    · have ha' := le_of_not_ge ha
      rw [max_eq_right ha', max_eq_left (neg_nonneg.mpr ha')]
      ring
  rw [← sub_smul, he, Complex.real_smul, div_eq_mul_inv]
  congr 1
  apply Complex.ext <;> simp [hr t ht]

 theorem leg_kernel_integrable (L : AnalyticLeg) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h L.W) {z : ℂ} (hz : z ∉ L.range) :
    Integrable (fun s : ℂ => (z - s)⁻¹) (legMeasure L h) := by
  haveI := legMeasure_finite L hh
  have hne : L.range.Nonempty := ⟨_, (0 : ℝ), ⟨le_refl _, zero_le_one⟩, rfl⟩
  have hpos : 0 < Metric.infDist z L.range :=
    (L.isCompact_range.isClosed.notMem_iff_infDist_pos hne).mp hz
  apply Integrable.of_bound ((measurable_const.sub measurable_id).inv.aestronglyMeasurable)
    (Metric.infDist z L.range)⁻¹
  filter_upwards [legMeasure_ae_mem_range L hh] with s hs
  change ‖(z - s)⁻¹‖ ≤ (Metric.infDist z L.range)⁻¹
  rw [norm_inv]
  apply inv_anti₀ hpos
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hs

/-- Negating the analytic density retains the geometry and its singular set. -/
def negate {ι : Type} [Fintype ι] (S : LegSystem ι) : LegSystem ι :=
  { S with h := fun i z => -S.h i z, hh := fun i => (S.hh i).neg }

@[simp] theorem negate_supp {ι : Type} [Fintype ι] (S : LegSystem ι) : (negate S).supp = S.supp := rfl

 theorem signed_system_transform {ι : Type} [Fintype ι] (S : LegSystem ι)
    (hr : ∀ i, SignedRealDensity (S.h i)) {z : ℂ} (hz : z ∉ S.supp) :
    cauchyTransform S.μ z - cauchyTransform (negate S).μ z = S.T z := by
  have hp : ∀ i ∈ Finset.univ, Integrable (fun s : ℂ => (z - s)⁻¹) (legMeasure (S.L i) (S.h i)) := by
    intro i hi
    exact leg_kernel_integrable (S.L i) (S.hh i) (fun h => hz (Or.inl (mem_iUnion.mpr ⟨i, h⟩)))
  have hm : ∀ i ∈ Finset.univ, Integrable (fun s : ℂ => (z - s)⁻¹)
      (legMeasure (S.L i) (fun w => -S.h i w)) := by
    intro i hi
    exact leg_kernel_integrable (S.L i) (S.hh i).neg (fun h => hz (Or.inl (mem_iUnion.mpr ⟨i, h⟩)))
  unfold cauchyTransform LegSystem.μ LegSystem.T
  change (∫ s, (z - s)⁻¹ ∂(∑ i, legMeasure (S.L i) (S.h i))) -
      (∫ s, (z - s)⁻¹ ∂(∑ i, legMeasure (S.L i) (fun w => -S.h i w))) = _
  rw [integral_finsetSum_measure hp, integral_finsetSum_measure hm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact signed_leg_transform (S.L i) (S.hh i) (hr i) (fun h => hz (Or.inl (mem_iUnion.mpr ⟨i, h⟩)))

end CatalanCore.Uniform.Decay.Machine.LownerField
