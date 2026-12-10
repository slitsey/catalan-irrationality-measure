module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.MarkedEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ResidueMatching
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.PathGeometry
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.HalfEnclosures
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Filter Topology Bornology RateIntegrals

theorem zero_model_eq_marked_three (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (Z : ZeroChartRoot t) :
    ∀ s∈Ioo (0:ℝ) 1, r 3 (infinityPath 0 (5/4) 2 s)=zeroPhysical Z.u s := by
  let γ := infinityPath 0 (5/4) 2
  have ht := infinityPath_tendsto_open_end 0 (by norm_num : (0:ℝ)<5/4) (by norm_num : (0:ℕ)<2)
  have hx : Tendsto (fun s : ℝ => γ s*r 3 (γ s)) (𝓝[<] 1)
      (𝓝 (-(AlgebraicData.b1 CatalanCore.GNV.g239):ℂ)) := by
    simpa [γ,Function.comp_def] using (hr.zero 3).comp ht
  have hi : ∀ᶠ s : ℝ in 𝓝[<] 1, s∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hup {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : 0<(γ s).im :=
    infinityPath_upper 0 (by norm_num) 2 hs
  have he := match_zero_residue (familyData t) γ (fun s => r 3 (γ s)) (zeroPhysical Z.u)
    (-(AlgebraicData.b1 CatalanCore.GNV.g239):ℂ)
    (by simpa using (tendsto_inf.mp ht).1) hx Z.zero (zero_simple_b1 (familyData t))
    (by filter_upwards [hi] with s hs; exact hr.quartic 3 (γ s) (hup hs))
    (by filter_upwards [hi] with s hs; exact Z.quartic s hs)
    (by
      filter_upwards [hi] with s hs
      intro hz
      have hh := hup hs
      rw [hz] at hh
      norm_num at hh)
  obtain ⟨s,hs,hmatch⟩ := (hi.and he).exists
  let T := Ioo (0:ℝ) 1
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  have hγ : Continuous (fun s : T => γ s) :=
    continuousOn_iff_continuous_domRestrict.mp (infinityPath_continuousOn 0 (5/4) 2)
  have hz : Continuous (fun s : T => zeroPhysical Z.u s) :=
    continuousOn_iff_continuous_domRestrict.mp Z.physical_continuous
  have hall := marked_path_identification (familyData t) r hr.analytic hr.quartic hr.injective
    (fun s : T => γ s) hγ (fun s => hup s.property)
    (fun s => infinityPath_ne_node t 0 (5/4) (by norm_num) 2 s)
    (fun s : T => zeroPhysical Z.u s) hz (fun s => Z.quartic s s.property)
    3 ⟨s,hs⟩ hmatch.symm
  intro s hs
  exact (hall ⟨s,hs⟩).symm
#print axioms zero_model_eq_marked_three
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
