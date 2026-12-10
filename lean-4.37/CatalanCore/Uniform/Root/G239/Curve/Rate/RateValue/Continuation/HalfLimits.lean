module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Set Filter Topology Complex
open scoped BigOperators

theorem halfPhysical_continuousOn (u : Fin 3 → ℝ → ℂ) (hu : ∀ i, Continuous (u i)) (k : Fin 4) :
    ContinuousOn (halfPhysical u k) (Ioo (0:ℝ) 1) := by
  have hfirst (i : Fin 3) : ContinuousOn (fun s => halfPhysical u i.castSucc s) (Ioo (0:ℝ) 1) := by
    simpa only [halfPhysical_primary] using chartPhysical_continuousOn i.castSucc (1/2) (5/4) (by norm_num) 1 (u i) (hu i)
  refine Fin.lastCases ?_ (fun i => ?_) k
  · change ContinuousOn (fun s => halfPhysical u 3 s) (Ioo (0:ℝ) 1)
    have hpath : ContinuousOn (infinityPath (1/2) (5/4) 1) (Ioo (0:ℝ) 1) := by
      intro s hs
      exact (infinityPath_hasDerivAt (1/2) (5/4) 1 (ne_of_gt hs.1)).continuousAt.continuousWithinAt
    have hnorm (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : infinityPath (1/2) (5/4) 1 s≠0 ∧ infinityPath (1/2) (5/4) 1 s-1≠0 := by
      have hz := infinityPath_upper (1/2) (by norm_num : (0:ℝ)<5/4) 1 hs
      constructor
      · intro he
        have hi : (infinityPath (1/2) (5/4) 1 s).im=0 := by rw [he]; rfl
        linarith
      · intro he
        have he' := sub_eq_zero.mp he
        have hi : (infinityPath (1/2) (5/4) 1 s).im=0 := by rw [he']; rfl
        linarith
    have hr : ContinuousOn (fun s => rootSum (infinityPath (1/2) (5/4) 1 s)) (Ioo (0:ℝ) 1) := by
      unfold rootSum
      exact (continuousOn_const.div (hpath.sub continuousOn_const) (fun s hs => (hnorm s hs).2)).sub
        (continuousOn_const.div hpath (fun s hs => (hnorm s hs).1))
    have hsum : ContinuousOn (fun s => ∑ i : Fin 3, halfPhysical u i.castSucc s) (Ioo (0:ℝ) 1) := by
      have heq : (fun s => ∑ i : Fin 3, halfPhysical u i.castSucc s)=
          ((fun s => halfPhysical u 0 s)+((fun s => halfPhysical u 1 s)+(fun s => halfPhysical u 2 s))) := by
        funext s
        simp [Fin.sum_univ_succ,Pi.add_apply]
      rw [heq]
      exact (hfirst 0).add ((hfirst 1).add (hfirst 2))
    have heq : (fun s => halfPhysical u 3 s)=
        (fun s => rootSum (infinityPath (1/2) (5/4) 1 s))-(fun s => ∑ i : Fin 3, halfPhysical u i.castSucc s) := by
      funext s
      rw [Pi.sub_apply,halfPhysical_last]
    rw [heq]
    exact hr.sub hsum
  · exact hfirst i

theorem rootSum_infinity (a h : ℝ) (hh : 0<h) (p : ℕ) (hp : 0<p) :
    Tendsto (fun s : ℝ => infinityPath a h p s*rootSum (infinityPath a h p s))
      (𝓝[>] 0) (𝓝 (-(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)-2*(AlgebraicData.beta CatalanCore.GNV.g239:ℂ))) := by
  have hm := infinityPath_ratio_infty a h hh p hp (-1)
  have hc : Tendsto (fun _ : ℝ => ((2*AlgebraicData.a3 CatalanCore.GNV.g239+AlgebraicData.b1 CatalanCore.GNV.g239:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 (((2*AlgebraicData.a3 CatalanCore.GNV.g239+AlgebraicData.b1 CatalanCore.GNV.g239:ℝ):ℂ))) := tendsto_const_nhds
  have ht := (hm.const_mul ((AlgebraicData.a2 CatalanCore.GNV.g239-AlgebraicData.b2 CatalanCore.GNV.g239:ℝ):ℂ)).sub hc
  have hl : ((AlgebraicData.a2 CatalanCore.GNV.g239-AlgebraicData.b2 CatalanCore.GNV.g239:ℝ):ℂ)*1-
      ((2*AlgebraicData.a3 CatalanCore.GNV.g239+AlgebraicData.b1 CatalanCore.GNV.g239:ℝ):ℂ)=
      -(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)-2*(AlgebraicData.beta CatalanCore.GNV.g239:ℂ) := by
    norm_num [AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,
      AlgebraicData.beta,CatalanCore.GNV.g239]
  rw [hl] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hs
  have hz := infinityPath_upper a hh p hs
  have hn : infinityPath a h p s≠0 := by intro he; simpa [he] using hz
  simp only [rootSum,Pi.sub_apply,Pi.mul_apply,sub_eq_add_neg]
  field_simp [hn]
  <;> ring

theorem halfValues_infinity (t : NodeParameter) (k : Fin 4) :
    Tendsto (fun s : ℝ => infinityPath (1/2) (5/4) 1 s*halfPhysical (halfValues t) k s)
      (𝓝[>] 0) (𝓝 (infinityMark k)) := by
  have hfirst (i : Fin 3) : Tendsto (fun s : ℝ => infinityPath (1/2) (5/4) 1 s*halfPhysical (halfValues t) i.castSucc s)
      (𝓝[>] 0) (𝓝 (infinityMark i.castSucc)) := by
    simpa only [halfPhysical_primary,halfValues] using
      chartPhysical_infinity i.castSucc (1/2) (5/4) (by norm_num) 1 (by norm_num) (halfModel t i).value (halfModel t i).continuous
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [show Fin.last 3=(3:Fin 4) by decide]
    have hsum : Tendsto (fun s : ℝ => ∑ i : Fin 3, infinityPath (1/2) (5/4) 1 s*halfPhysical (halfValues t) i.castSucc s)
        (𝓝[>] 0) (𝓝 (∑ i : Fin 3, infinityMark i.castSucc)) := by
      simpa [Fin.sum_univ_succ] using (hfirst 0).add ((hfirst 1).add (hfirst 2))
    have ht := (rootSum_infinity (1/2) (5/4) (by norm_num) 1 (by norm_num)).sub hsum
    have hl : -(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)-2*(AlgebraicData.beta CatalanCore.GNV.g239:ℂ)-
        (∑ i : Fin 3, infinityMark i.castSucc)=infinityMark 3 := by
      norm_num [Fin.sum_univ_succ,infinityMark,AlgebraicData.a1,AlgebraicData.beta,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
    rw [hl] at ht
    convert ht using 1
    funext s
    rw [halfPhysical_last,mul_sub,Finset.mul_sum]
  · exact hfirst i

#print axioms halfValues_infinity
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
