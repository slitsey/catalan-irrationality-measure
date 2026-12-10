module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.MarkedEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ResidueMatching
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.PathGeometry
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.HalfEnclosures
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Filter Topology Bornology RateIntegrals

theorem half_model_simple_label (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) (j : Fin 2) :
    let k : Fin 4 := if j=0 then 0 else 2
    ∀ s∈Ioo (0:ℝ) 1, r k (infinityPath (1/2) (5/4) 1 s)=halfPhysical H.u k s := by
  dsimp only
  let k : Fin 4 := if j=0 then 0 else 2
  let c : ℂ := if j=0 then -(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ) else 0
  let γ := infinityPath (1/2) (5/4) 1
  have hc : ((![-AlgebraicData.a1 CatalanCore.GNV.g239,-AlgebraicData.beta CatalanCore.GNV.g239,
      0,-AlgebraicData.beta CatalanCore.GNV.g239] : Fin 4 → ℝ) k:ℂ)=c := by
    fin_cases j <;> norm_num [k,c]
  have ht := infinityPath_tendsto_open_infty (1/2) (by norm_num : (0:ℝ)<5/4) (by norm_num : (0:ℕ)<1)
  have hx : Tendsto (fun s : ℝ => γ s*r k (γ s)) (𝓝[>] 0) (𝓝 c) := by
    simpa only [γ,Function.comp_def,hc] using (hr.infinity k).comp ht
  have hy : Tendsto (fun s : ℝ => γ s*halfPhysical H.u k s) (𝓝[>] 0) (𝓝 c) := by
    simpa only [γ,hc] using H.infinity k
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have hup {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : 0<(γ s).im :=
    infinityPath_upper (1/2) (by norm_num) 1 hs
  have hz : Tendsto (fun s : ℝ => (γ s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded.comp (tendsto_inf.mp ht).1
  have he := match_infinity_residue (familyData t) γ (fun s => r k (γ s))
    (halfPhysical H.u k) c hz hx hy (infinity_simple_residue (familyData t) j)
    (by filter_upwards [hi] with s hs; exact hr.quartic k (γ s) (hup hs))
    (by filter_upwards [hi] with s hs; exact H.quartic k s hs)
    (by
      filter_upwards [hi] with s hs
      intro hzero
      have hh := hup hs
      rw [hzero] at hh
      norm_num at hh)
  obtain ⟨s,hs,hmatch⟩ := (hi.and he).exists
  let T := Ioo (0:ℝ) 1
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  have hγ : Continuous (fun s : T => γ s) :=
    continuousOn_iff_continuous_domRestrict.mp (infinityPath_continuousOn (1/2) (5/4) 1)
  have hmodel (k : Fin 4) : Continuous (fun s : T => halfPhysical H.u k s) :=
    continuousOn_iff_continuous_domRestrict.mp (H.physical_continuous k)
  have hmarked : Continuous (fun s : T => r k (γ s)) :=
    continuous_iff_continuousAt.mpr (fun s => (hr.analytic k (γ s) (hup s.property)).continuousAt.comp (f := fun s : T => γ s) hγ.continuousAt)
  have hall := enumeration_eq_of_one_point (fun k (s : T) => halfPhysical H.u k s)
    (fun s : T => r k (γ s)) hmodel hmarked (fun s => H.injective s s.property)
    (fun s => upper_roots_cover (familyData t) _ (H.injective s s.property) (hup s.property)
      (fun i => H.quartic i s s.property) (hr.quartic k (γ s) (hup s.property))) k ⟨s,hs⟩ hmatch
  intro s hs
  exact hall ⟨s,hs⟩

theorem half_model_eq_marked_zero (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) :
    ∀ s∈Ioo (0:ℝ) 1, r 0 (infinityPath (1/2) (5/4) 1 s)=halfPhysical H.u 0 s := by
  simpa using half_model_simple_label t r hr H 0

theorem half_model_eq_marked_two (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) :
    ∀ s∈Ioo (0:ℝ) 1, r 2 (infinityPath (1/2) (5/4) 1 s)=halfPhysical H.u 2 s := by
  simpa using half_model_simple_label t r hr H 1
#print axioms half_model_simple_label
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
