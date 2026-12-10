module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinLabels
public import CatalanCore.Uniform.Root.G239.Curve.Loop.UpperBoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Filter Topology RateIntegrals

theorem halfPhysical_continuousOn_end (t : NodeParameter) (H : HalfChartRoots t) (k : Fin 4) :
    ContinuousOn (halfPhysical H.u k) (Icc (1/2:ℝ) 1) := by
  let γ := infinityPath (1/2) (5/4) 1
  have hγ : ContinuousOn γ (Icc (1/2:ℝ) 1) := by
    unfold γ infinityPath
    fun_prop (disch := intro s hs; linarith [hs.1])
  have hden (a : ℂ) (ha : a.re≠-(1/2:ℝ)) :
      ∀ s∈Icc (1/2:ℝ) 1, γ s+a≠0 := by
    intro s hs he
    apply ha
    have hh := congrArg Complex.re he
    simp only [Complex.add_re,Complex.zero_re,γ,infinityPath_re] at hh
    linarith
  have href (i : Fin 3) : ContinuousOn (fun s => halfReference i (γ s)) (Icc (1/2:ℝ) 1) := by
    exact continuousOn_const.div (hγ.add continuousOn_const) (hden I (by norm_num))
  have hy (i : Fin 3) : ContinuousOn
      (fun s => halfReference i (γ s)+(s:ℂ)^2*H.u i s) (Icc (1/2:ℝ) 1) :=
    (href i).add ((Complex.continuous_ofReal.pow 2).continuousOn.mul
      ((H.continuous i).mono (by intro s hs; exact ⟨by linarith [hs.1],hs.2⟩)))
  have htotal : ContinuousOn (fun s => rootSum (γ s)) (Icc (1/2:ℝ) 1) := by
    have hz : ∀ s∈Icc (1/2:ℝ) 1, γ s≠0 := by
      simpa only [add_zero] using hden 0 (by norm_num)
    have hzm : ∀ s∈Icc (1/2:ℝ) 1, γ s-1≠0 := by
      simpa only [sub_eq_add_neg] using hden (-1) (by norm_num)
    exact (continuousOn_const.div (hγ.sub continuousOn_const) hzm).sub
      (continuousOn_const.div hγ hz)
  change ContinuousOn (fun s => halfPhysical H.u k s) _
  by_cases hk : k.val<3
  · simpa only [halfPhysical,hk,↓reduceDIte] using hy ⟨k.val,hk⟩
  · apply (htotal.sub ((hy 0).add ((hy 1).add (hy 2)))).congr
    intro s hs
    simp [halfPhysical,hk,Fin.sum_univ_succ,γ]

#print axioms halfPhysical_continuousOn_end
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
