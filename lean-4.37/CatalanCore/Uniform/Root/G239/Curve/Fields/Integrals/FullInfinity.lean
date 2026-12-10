module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.ExteriorData
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.InfinityMark
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.InfinityPrimitive
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.ReflectionLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open scoped ComplexConjugate
open CatalanCore.Uniform.Decay.Machine.RH

 theorem continuousWithinAt_of_upper_germ {f F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F x)
    (he : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 ≤ z.im → f z=F z) :
    ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
  have hx : f (x : ℂ)=F x := (mem_of_mem_nhds he) (by simp)
  have ht := hF.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ) ≤ 𝓝 (x : ℂ))
  rw [← hx] at ht
  apply ht.congr'
  change ∀ᶠ z : ℂ in (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}), F z=f z
  rw [eventually_inf_principal]
  filter_upwards [he] with z hz hi
  exact (hz hi).symm

 theorem upperReflection_mul_id (f : ℂ → ℂ) :
    upperReflection (fun z => z*f z)=(fun z => z*upperReflection f z) := by
  funext z
  by_cases hz : 0 ≤ z.im
  · simp [upperReflection,hz]
  · simp [upperReflection,hz,map_mul]

 theorem SheetFields.corrected_reflection_differentiable {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4) {z : ℂ}
    (hz : Ends.exteriorRadius e < ‖z‖) : DifferentiableAt ℂ (upperReflection (correctedSheet P y k)) z := by
  apply upperReflection_differentiableAt_exterior (R := Ends.exteriorRadius e) ?_ ?_
    (fun x hx => hy.corrected_real_exterior k hx) hz
  · intro w hw hwi
    exact (hy.correctedSheet_holo k).differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hwi)
  · intro x hx
    obtain ⟨I,hI,hxI,hx0,hxm,hxp,hout⟩ := Ends.exterior_interval e hx
    exact hy.corrected_germ k I hxI hx0 hxm hxp

 theorem SheetFields.corrected_reflection_mark {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) (k : Fin 4) :
    Tendsto (fun z : ℂ => z*upperReflection (correctedSheet P y k) z) (cobounded ℂ)
      (𝓝 (((![1,0,0,-1] : Fin 4 → ℝ) k : ℝ) : ℂ)) := by
  have hc (x : ℝ) (hx : Ends.exteriorRadius e < ‖(x : ℂ)‖) :
      ContinuousWithinAt (fun z : ℂ => z*correctedSheet P y k z) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
    obtain ⟨I,hI,hxI,hx0,hxm,hxp,hout⟩ := Ends.exterior_interval e hx
    obtain ⟨F,hF,hFe⟩ := hy.corrected_germ k I hxI hx0 hxm hxp
    exact continuousWithinAt_id.mul (continuousWithinAt_of_upper_germ hF hFe)
  have ht := tendsto_upperReflection_infty hc (hy.corrected_mark_infty h k)
  rw [upperReflection_mul_id] at ht
  exact ht

 theorem SheetFields.corrected_primitive_infty {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {g : ℂ → ℂ} (k : Fin 4) (hd : ∀ z : ℂ, 0 < z.im → HasDerivAt g (correctedSheet P y k z) z) :
    ∃ L : ℂ, Tendsto (fun z => g z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 L) := by
  have hdf (z : ℂ) (hz : Ends.exteriorRadius e < ‖z‖) := hy.corrected_reflection_differentiable k hz
  have hmark := hy.corrected_reflection_mark h k
  have hd' (z : ℂ) (hz : 0 < z.im) : HasDerivAt g (upperReflection (correctedSheet P y k) z) z := by
    simpa only [upperReflection,hz.le,ite_true] using hd z hz
  obtain ⟨L,hL⟩ := primitive_limit_at_infinity hdf hmark hd'
  have ha : (((![1,0,0,-1] : Fin 4 → ℝ) k : ℝ) : ℂ)=(![1,0,0,-1] : Fin 4 → ℂ) k := by
    fin_cases k <;> norm_num
  exact ⟨L,by simpa only [ha] using hL⟩

#print axioms SheetFields.corrected_primitive_infty
end CatalanCore.Uniform.Root.G239.Curve
