module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.HalfBoundary
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.HalfIdentification
public import CatalanCore.Uniform.Root.G239.Curve.Loop.TransformedIdentification
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Filter Topology RateIntegrals

theorem marked_limit_half (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) (k : Fin 4) :
    Tendsto (r k) (𝓝[{z : ℂ | 0<z.im}] (1/2:ℂ)) (𝓝 (halfPhysical H.u k 1)) := by
  obtain ⟨L,hL⟩ := LoopLabels.upper_root_limit_at_half (familyData t) (r k)
    (hr.analytic k).continuousOn (hr.quartic k)
  have hp : Tendsto (infinityPath (1/2) (5/4) 1) (𝓝[<] (1:ℝ))
      (𝓝[{z : ℂ | 0<z.im}] (1/2:ℂ)) := by
    simpa using infinityPath_tendsto_open_end (1/2) (by norm_num : (0:ℝ)<5/4)
      (by norm_num : (0:ℕ)<1)
  have hm := hL.comp hp
  have hmatch := half_model_eq_marked t r hr H k
  have he : Tendsto (halfPhysical H.u k) (𝓝[<] (1:ℝ)) (𝓝 L) := hm.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with s hs
    exact hmatch s hs)
  have hfilter : 𝓝[<] (1:ℝ)≤𝓝[Icc (1/2:ℝ) 1] 1 := by
    apply le_inf nhdsWithin_le_nhds
    apply Filter.le_principal_iff.mpr
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ)<1)] with s hs
    exact ⟨hs.1.le,hs.2.le⟩
  have hc := (halfPhysical_continuousOn_end t H k 1 (by norm_num)).tendsto.mono_left hfilter
  have heq : L=halfPhysical H.u k 1 := tendsto_nhds_unique he hc
  simpa only [heq] using hL

theorem cubicPath_tendsto_zero_open_upper (t : NodeParameter) :
    Tendsto (cubicPath (familyData t).w) (𝓝[>] (0:ℝ))
      (𝓝[{z : ℂ | 0<z.im}] (1/2:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [cubicPath_zero] using ((cubicPath_continuous (familyData t).w).tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hs
    exact cubicPath_im_pos (familyData t).w (familyData_im t) s hs

theorem marked_cubic_limit_zero (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) (k : Fin 4) :
    Tendsto (fun s : ℝ => r k (cubicPath (familyData t).w s)) (𝓝[>] 0)
      (𝓝 (halfPhysical H.u k 1)) :=
  (marked_limit_half t r hr H k).comp (cubicPath_tendsto_zero_open_upper t)
#print axioms marked_cubic_limit_zero
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
