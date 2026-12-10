module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Primitive
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Marking

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem tendsto_self_div_sub_const (c : ℂ) :
    Tendsto (fun z : ℂ => z/(z-c)) (cobounded ℂ) (𝓝 (1 : ℂ)) := by
  have ht : Tendsto (fun z : ℂ => (1-c*z⁻¹)⁻¹) (cobounded ℂ) (𝓝 (1 : ℂ)) := by
    simpa only [mul_zero,sub_zero,inv_one] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_inv₀_cobounded.const_mul c)).inv₀ (by simp)
  apply ht.congr'
  have hn : ∀ᶠ z : ℂ in cobounded ℂ, max ‖c‖ 0+1 < ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (max ‖c‖ 0+1))
  filter_upwards [hn] with z hz
  have hz0 : z ≠ 0 := by intro he; subst z; simp only [norm_zero] at hz; linarith [le_max_right ‖c‖ 0]
  have hzc : z ≠ c := by intro he; subst z; linarith [le_max_left ‖c‖ 0]
  field_simp [hz0,sub_ne_zero.mpr hzc]
  <;> ring

 theorem SheetFields.corrected_mark_infty {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) (k : Fin 4) :
    Tendsto (fun z : ℂ => z*correctedSheet P y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 (((![1,0,0,-1] : Fin 4 → ℝ) k : ℝ) : ℂ)) := by
  let L := cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}
  have hzs : Tendsto (fun z : ℂ => z/Beta.sq z) L (𝓝 (1 : ℂ)) := by
    simpa only [inv_div,inv_one] using (Beta.tendsto_sq_ratio.inv₀ (by norm_num : (1 : ℂ) ≠ 0)).mono_left
      (inf_le_left : L ≤ cobounded ℂ)
  have hz1 := (tendsto_self_div_sub_const 1).mono_left (inf_le_left : L ≤ cobounded ℂ)
  have hz0 : Tendsto (fun z : ℂ => z/z) L (𝓝 (1 : ℂ)) := by
    simpa only [sub_zero] using (tendsto_self_div_sub_const 0).mono_left (inf_le_left : L ≤ cobounded ℂ)
  have hnR : (P.n0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast h.admissible.1)
  have hnC : (P.n0 : ℂ) ≠ 0 := by exact_mod_cast h.admissible.1.ne'
  fin_cases k
  · change Tendsto (fun z : ℂ => z*correctedSheet P y 0 z) L (𝓝 (1 : ℂ))
    have ht := (hy.mark_infty 0).add
      (((hzs.const_mul ((P.g0/P.n0 : ℝ) : ℂ)).sub (hz1.const_mul ((P.h0/P.n0 : ℝ) : ℂ))).add
        (hz0.const_mul (((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ) : ℂ)))
    have hc : (-(AlgebraicData.a1 P) : ℂ)+
        ((((P.g0/P.n0 : ℝ) : ℂ)*1-((P.h0/P.n0 : ℝ) : ℂ)*1)+
          (((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ) : ℂ)*1)=1 := by
      unfold AlgebraicData.a1
      push_cast
      field_simp [hnC]
      <;> ring
    norm_num at ht hc
    rw [hc] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro z
    simp [correctedSheet,div_eq_mul_inv]
    <;> ring
  · change Tendsto (fun z : ℂ => z*correctedSheet P y 1 z) L (𝓝 (0 : ℂ))
    have ht := (hy.mark_infty 1).add
      ((((hzs.const_mul ((P.g0/P.n0 : ℝ) : ℂ)).neg).sub (hz1.const_mul ((P.h0/P.n0 : ℝ) : ℂ))).add
        (hz0.const_mul (((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ) : ℂ)))
    have hc : (-(AlgebraicData.beta P) : ℂ)+
        ((-(((P.g0/P.n0 : ℝ) : ℂ)*1)-((P.h0/P.n0 : ℝ) : ℂ)*1)+
          (((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ) : ℂ)*1)=0 := by
      unfold AlgebraicData.beta AlgebraicData.b1 AlgebraicData.b2
      push_cast
      field_simp [hnC]
      <;> ring
    norm_num at ht hc
    rw [hc] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro z
    simp [correctedSheet,div_eq_mul_inv]
    <;> ring
  · change Tendsto (fun z : ℂ => z*correctedSheet P y 2 z) L (𝓝 (0 : ℂ))
    have ht2 := hy.mark_infty 2
    norm_num at ht2
    apply ht2.congr'
    exact Filter.Eventually.of_forall (fun z => by simp [correctedSheet])
  · norm_num
    change Tendsto (fun z : ℂ => z*correctedSheet P y 3 z) L (𝓝 (-1 : ℂ))
    have ht := (hy.mark_infty 3).add
      ((hz0.const_mul ((P.b0/P.n0 : ℝ) : ℂ)).add (hz1.const_mul ((P.q0/P.n0 : ℝ) : ℂ)))
    have hc : (-(AlgebraicData.beta P) : ℂ)+
        (((P.b0/P.n0 : ℝ) : ℂ)*1+((P.q0/P.n0 : ℝ) : ℂ)*1)= -1 := by
      unfold AlgebraicData.beta AlgebraicData.b1 AlgebraicData.b2
      push_cast
      ring
    norm_num at ht hc
    rw [hc] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro z
    simp [correctedSheet,div_eq_mul_inv]
    <;> ring

#print axioms SheetFields.corrected_mark_infty
end CatalanCore.Uniform.Root.G239.Curve
