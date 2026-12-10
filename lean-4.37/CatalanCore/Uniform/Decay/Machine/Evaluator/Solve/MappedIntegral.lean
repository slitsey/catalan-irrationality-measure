module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.MappedSampleSound
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.LinearColumns
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals.Coefficients Set Filter MeasureTheory
open scoped Topology BigOperators

namespace CoefficientSlot

 theorem value_eq_physicalIntegral {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) :
    S.value Y x=(∫ t in Ioo (0 : ℝ) 1,S.physicalIntegrand Y x t).re := by
  simp [value,physicalIntegrand,integral_const_mul]

 theorem physical_continuousOn {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ)
    (hy : S.descriptor.IsBranch (S.map x) (Y x)) :
    ContinuousOn (S.physicalIntegrand Y x) (Ioo (0 : ℝ) 1) :=
  continuousOn_const.mul (CurveIntegral.integrand_continuousOn hy)

 theorem physical_norm_le {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ)
    (hb : S.descriptor.Bounded (S.map x) (Y x)) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    ‖S.physicalIntegrand Y x t‖≤(S.amplitude : ℝ) := by
  have hK : (0 : ℝ)≤S.amplitude := by exact_mod_cast S.amplitude_pos.le
  have h := mul_le_mul_of_nonneg_left (S.bounded_norm_le_one hb ht) hK
  simpa [physicalIntegrand,norm_mul,abs_of_nonneg hK] using h

private theorem physicalDifferential_continuousOn {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ)
    (hy : ∀ᶠ u in 𝓝 x,S.descriptor.IsBranch (S.map u) (Y u)) :
    ContinuousOn (S.physicalDifferential Y x) (Ioo (0 : ℝ) 1) := by
  let L : Fin n → (Fin n → ℝ) →L[ℝ] ℂ := fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)
  have he : EqOn (S.physicalDifferential Y x)
      (fun t => ∑ k,(S.directional k).physicalIntegrand Y x t • L k) (Ioo (0 : ℝ) 1) := by
    intro t ht
    ext v
    rw [linear_apply_columns]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [(S.physical_hasFDerivAt_columns Y x ht hy).2 k]
    simp [L,Complex.real_smul,mul_comm]
  apply ContinuousOn.congr _ he
  apply continuousOn_finsetSum
  intro k hk
  exact ((S.directional k).physical_continuousOn Y x (S.directional_isBranch k hy.self_of_nhds)).smul continuousOn_const

/-- Actual parameter derivatives require one integral per geometric direction, regardless
of the ambient coefficient dimension. -/
theorem value_hasFDerivAt {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ)
    (hv : ∀ᶠ u in 𝓝 x,S.descriptor.IsBranch (S.map u) (Y u) ∧
      S.descriptor.Bounded (S.map u) (Y u) ∧
      ∀ k,(S.directional k).descriptor.Bounded ((S.directional k).map u) (Y u)) :
    ∃ D : (Fin n → ℝ) →L[ℝ] ℝ,HasFDerivAt (S.value Y) D x ∧
      ∀ k,D (Pi.single k 1)=(S.directional k).value Y x := by
  obtain ⟨U,hU,hUo,hxU⟩ := eventually_nhds_iff.mp hv
  have hnear : ∀ u∈U,∀ᶠ v in 𝓝 u,S.descriptor.IsBranch (S.map v) (Y v) := by
    intro u hu
    filter_upwards [hUo.mem_nhds hu] with v hv
    exact (hU v hv).1
  let bound : ℝ := ∑ k,(S.directionalAmplitude k : ℝ)
  have hbint : IntegrableOn (fun _ : ℝ => bound) (Ioo (0 : ℝ) 1) := integrableOn_const (hs := by simp)
  have hbound : ∀ u∈U,∀ t∈Ioo (0 : ℝ) 1,‖S.physicalDifferential Y u t‖≤bound := by
    intro u hu t ht
    apply opNorm_le_column_sum
    intro k
    rw [(S.physical_hasFDerivAt_columns Y u ht (hnear u hu)).2 k]
    exact (S.directional k).physical_norm_le Y u ((hU u hu).2.2 k) ht
  have hmeas : AEStronglyMeasurable (S.physicalDifferential Y x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (physicalDifferential_continuousOn S Y x (hnear x hxU)).aestronglyMeasurable measurableSet_Ioo
  have hDint : IntegrableOn (S.physicalDifferential Y x) (Ioo (0 : ℝ) 1) :=
    hbint.mono' hmeas ((ae_restrict_mem measurableSet_Ioo).mono (hbound x hxU))
  have hd : HasFDerivAt (fun u => ∫ t in Ioo (0 : ℝ) 1,S.physicalIntegrand Y u t)
      (∫ t in Ioo (0 : ℝ) 1,S.physicalDifferential Y x t) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := S.physicalDifferential Y) (s := U) (bound := fun _ => bound) (hUo.mem_nhds hxU)
    · filter_upwards [hv] with u hu
      exact (S.physical_continuousOn Y u hu.1).aestronglyMeasurable measurableSet_Ioo
    · exact (integrand_integrable (hU x hxU).1 (hU x hxU).2.1).const_mul (S.amplitude : ℂ)
    · exact hmeas
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact fun u hu => hbound u hu t ht
    · exact hbint
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact fun u hu => (S.physical_hasFDerivAt_columns Y u ht (hnear u hu)).1
  refine ⟨Complex.reCLM.comp (∫ t in Ioo (0 : ℝ) 1,S.physicalDifferential Y x t),?_,?_⟩
  · have heval : S.value Y=(fun u => (∫ t in Ioo (0 : ℝ) 1,S.physicalIntegrand Y u t).re) :=
      funext (S.value_eq_physicalIntegral Y)
    rw [heval]
    simpa only [Function.comp_def,Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp x hd
  · intro k
    change ((∫ t in Ioo (0 : ℝ) 1,S.physicalDifferential Y x t) (Pi.single k 1)).re=_
    rw [ContinuousLinearMap.integral_apply hDint,(S.directional k).value_eq_physicalIntegral]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (S.physical_hasFDerivAt_columns Y x ht (hnear x hxU)).2 k

end CoefficientSlot

#print axioms CoefficientSlot.value_hasFDerivAt

end CatalanCore.Uniform.Decay.Machine.SolveAux
