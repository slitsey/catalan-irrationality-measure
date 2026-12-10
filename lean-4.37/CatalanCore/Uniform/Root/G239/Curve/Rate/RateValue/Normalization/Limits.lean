module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Defs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Bornology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem reference_log_joukowski_limit :
    Tendsto (fun z:ℂ => Real.log ‖z+Beta.sqUpper z‖-Real.log ‖z‖)
      (cobounded ℂ ⊓ 𝓟 {z:ℂ | 0≤z.im}) (𝓝 (Real.log 2)) := by
  have hh:=Beta.tendsto_z₂_ratio.norm.log (by norm_num : ‖(2:ℂ)‖≠0)
  norm_num only [Complex.norm_ofNat] at hh
  apply (hh.mono_left (inf_le_left : cobounded ℂ ⊓ 𝓟 {z:ℂ | 0≤z.im} ≤ cobounded ℂ)).congr'
  filter_upwards [(eventually_ne_cobounded (0:ℂ)).filter_mono inf_le_left,
    (show ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z:ℂ | 0≤z.im},0≤z.im from
      Filter.Eventually.filter_mono inf_le_right (by simp))] with z hz hzim
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (Beta.z₂_ne_zero z)) (norm_ne_zero_iff.mpr hz)]
  simp only [Beta.z₂,←Beta.sqUpper_eq_sq hzim]

theorem referencePotential_limit (C : Curve CatalanCore.GNV.g239) (k : Fin 4) :
    Tendsto (referencePotential C k) (cobounded ℂ ⊓ 𝓟 {z:ℂ | 0≤z.im})
      (𝓝 (C.l k+referenceInfinityOffset k)) := by
  let U := cobounded ℂ ⊓ 𝓟 {z:ℂ | 0≤z.im}
  have hi := ((log_norm_shift_limit Complex.I).mono_left (inf_le_left : U≤cobounded ℂ))
  have hm := ((log_norm_shift_limit (-1)).mono_left (inf_le_left : U≤cobounded ℂ))
  have hz := reference_log_joukowski_limit
  have hg := shiftedPrimitive_limit C k
  fin_cases k
  · have hh := ((hg.add (hi.const_mul (1+AlgebraicData.a1 CatalanCore.GNV.g239))).sub
      (hz.const_mul (21/232:ℝ))).add (hm.const_mul (15/232:ℝ))
    convert hh using 1
    · funext z
      norm_num [referencePotential,shiftedPrimitive,infinityCoefficient,AlgebraicData.a1,
        AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
      <;> ring
    · simp [referenceInfinityOffset,sub_eq_add_neg]
  · have hh := ((hg.add (hi.const_mul (AlgebraicData.beta CatalanCore.GNV.g239))).add
      (hz.const_mul (21/232:ℝ))).add (hm.const_mul (15/232:ℝ))
    convert hh using 1
    · funext z
      norm_num [referencePotential,shiftedPrimitive,infinityCoefficient,AlgebraicData.beta,
        AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
      <;> ring
    · simp [referenceInfinityOffset,sub_eq_add_neg]
  · convert hg using 1
    · funext z; simp [referencePotential,shiftedPrimitive,infinityCoefficient]
    · simp [referenceInfinityOffset]
  · convert hg using 1
    · funext z; simp [referencePotential,shiftedPrimitive,infinityCoefficient,sub_neg_eq_add]
    · simp [referenceInfinityOffset]

#print axioms referencePotential_limit
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

