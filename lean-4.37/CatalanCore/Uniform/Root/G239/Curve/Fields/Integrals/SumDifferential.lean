module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Vieta

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem SheetFields.sum_corrected_off_node {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {z : ℂ} (hz : 0 < z.im) (hzw : z ≠ d.w) : ∑ k, correctedSheet P y k z=0 := by
  have hsplit : (∑ k, correctedSheet P y k z)=(∑ k, y k z)+
      (-2*(P.h0/P.n0 : ℝ)/(z-1)+2*((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ)/z+
        (P.b0/P.n0 : ℝ)/z+(P.q0/P.n0 : ℝ)/(z-1)) := by
    simp [Fin.sum_univ_succ,correctedSheet]
    <;> ring
  rw [hsplit,hy.sum_sheets_off_node h hz hzw]
  unfold AlgebraicData.a2 AlgebraicData.b2 AlgebraicData.a3 AlgebraicData.b1
  push_cast
  simp only [div_eq_mul_inv]
  ring

 theorem continuous_upper_zero_off_point {f : ℂ → ℂ} {w : ℂ}
    (hc : ContinuousOn f {z : ℂ | 0 < z.im})
    (hz : ∀ z : ℂ, 0 < z.im → z ≠ w → f z=0) : ∀ z : ℂ, 0 < z.im → f z=0 := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hzi
  by_cases hzw : z=w
  · subst z
    have hUn : ∀ᶠ z : ℂ in 𝓝 w, 0 < z.im := ho.mem_nhds hzi
    have he : f =ᶠ[𝓝[≠] w] (fun _ => (0 : ℂ)) := by
      filter_upwards [hUn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz' hne
      exact hz z hz' hne
    exact tendsto_nhds_unique ((hc.continuousAt (ho.mem_nhds hzi)).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' he.symm)
  · exact hz z hzi hzw

 theorem SheetFields.sum_corrected {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    ∀ z : ℂ, 0 < z.im → ∑ k, correctedSheet P y k z=0 := by
  apply continuous_upper_zero_off_point (w := d.w) ?_ (fun z hz hzw => hy.sum_corrected_off_node h hz hzw)
  have hf : (fun z => ∑ k, correctedSheet P y k z)=
      (fun z => correctedSheet P y 0 z+correctedSheet P y 1 z+
        correctedSheet P y 2 z+correctedSheet P y 3 z) := by
    funext z; simp [Fin.sum_univ_succ]; ring
  rw [hf]
  exact (((hy.correctedSheet_holo 0).continuousOn.add (hy.correctedSheet_holo 1).continuousOn).add
    (hy.correctedSheet_holo 2).continuousOn).add (hy.correctedSheet_holo 3).continuousOn

#print axioms SheetFields.sum_corrected
end CatalanCore.Uniform.Root.G239.Curve
