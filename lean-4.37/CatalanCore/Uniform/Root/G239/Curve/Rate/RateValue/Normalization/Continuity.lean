module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Defs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem referencePotential_continuousWithin (C : Curve CatalanCore.GNV.g239) (k : Fin 4)
    (a : ℝ) (ha : k=0 ∨ k=1 → a≠0 ∧ a≠1) :
    ContinuousWithinAt (referencePotential C k) {z:ℂ | 0≤z.im} (a:ℂ) := by
  have hgi:=(C.g_cont k (a:ℂ) (by simp))
  have hi : (a:ℂ)+Complex.I≠0 := by intro he; have hh:=congrArg Complex.im he; simp at hh
  have hlogI : ContinuousWithinAt (fun z:ℂ => Real.log ‖z+Complex.I‖)
      {z:ℂ | 0≤z.im} (a:ℂ) :=
    (((continuousAt_id.add continuousAt_const).norm).log (norm_ne_zero_iff.mpr hi)).continuousWithinAt
  have hz : ContinuousWithinAt (fun z:ℂ => Real.log ‖z+Beta.sqUpper z‖)
      {z:ℂ | 0≤z.im} (a:ℂ) :=
    (((continuousAt_id.add (Beta.continuousAt_sqUpper (by simp))).norm).log
      (norm_ne_zero_iff.mpr (Beta.add_sqUpper_ne_zero (a:ℂ)))).continuousWithinAt
  have hg:=Complex.continuous_re.continuousAt.comp_continuousWithinAt hgi
  fin_cases k
  · have hn:=ha (Or.inl rfl)
    have h0 : (a:ℂ)≠0 := by exact_mod_cast hn.1
    have h1 : (a:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hn.2)
    convert (((hg.add (hlogI.const_mul (AlgebraicData.a1 CatalanCore.GNV.g239))).sub
      (hz.const_mul (21/232:ℝ))).add
        (((continuousAt_id.sub continuousAt_const).norm.log (norm_ne_zero_iff.mpr h1)).continuousWithinAt.const_mul (15/232:ℝ))).sub
          ((continuousAt_id.norm.log (norm_ne_zero_iff.mpr h0)).continuousWithinAt.const_mul (AlgebraicData.a3 CatalanCore.GNV.g239)) using 1
    funext z
    simp [referencePotential,Function.comp_apply]
    ring
  · have hn:=ha (Or.inr rfl)
    have h0 : (a:ℂ)≠0 := by exact_mod_cast hn.1
    have h1 : (a:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hn.2)
    convert (((hg.add (hlogI.const_mul (AlgebraicData.beta CatalanCore.GNV.g239))).add
      (hz.const_mul (21/232:ℝ))).add
        (((continuousAt_id.sub continuousAt_const).norm.log (norm_ne_zero_iff.mpr h1)).continuousWithinAt.const_mul (15/232:ℝ))).sub
          ((continuousAt_id.norm.log (norm_ne_zero_iff.mpr h0)).continuousWithinAt.const_mul (AlgebraicData.a3 CatalanCore.GNV.g239)) using 1
    funext z
    simp [referencePotential,Function.comp_apply]
    ring
  · convert hg using 1
    funext z
    simp [referencePotential,Function.comp_apply]
  · convert hg.add hlogI using 1
    funext z
    simp [referencePotential,Function.comp_apply]

#print axioms referencePotential_continuousWithin
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
