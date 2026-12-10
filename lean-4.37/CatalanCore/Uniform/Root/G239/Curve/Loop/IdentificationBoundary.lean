module
public import CatalanCore.Uniform.Root.G239.Curve.Sheet
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Filter Topology

theorem sheet_eq_from_right_boundary_except
    (Q : ℝ → ℂ → ℂ) (v u y : ℝ → ℂ) (r a : ℝ) (ha : a∈Ioo (0:ℝ) 1)
    (hv : Continuous v) (hu : Continuous u) (hy : ContinuousOn y (Ioo (0:ℝ) 1))
    (hyend : Tendsto y (𝓝[<] (1:ℝ)) (𝓝 (u 1)))
    (hinterior : ∀ s∈Icc (0:ℝ) 1, ‖u s-v s‖<r)
    (hroot : ∀ s∈Ioo (0:ℝ) 1, s≠a → Q s (y s)=0)
    (hunique : ∀ s∈Icc (0:ℝ) 1, ∀ z, Q s z=0 → ‖z-v s‖≤r → z=u s) :
    ∀ s∈Ioo (0:ℝ) 1, y s=u s := by
  have hnorm := (hyend.sub (hv.tendsto 1 |>.mono_left nhdsWithin_le_nhds)).norm
  have hsmall := hnorm.eventually (isOpen_Iio.eventually_mem (hinterior 1 (by norm_num)))
  have hseed : ∃ s∈Ioo a 1, ‖y s-v s‖<r := by
    have hh : ∀ᶠ s in 𝓝[<] (1:ℝ), s∈Ioo a 1 ∧ ‖y s-v s‖<r := by
      filter_upwards [hsmall,Ioo_mem_nhdsLT ha.2] with s hs hsi
      exact ⟨hsi,hs⟩
    exact hh.exists
  obtain ⟨s0,hs0,h0⟩ := hseed
  let R := Ioo a 1
  letI : PreconnectedSpace R := Subtype.preconnectedSpace isPreconnected_Ioo
  have hR (s : R) : (s:ℝ)∈Icc (0:ℝ) 1 := ⟨le_of_lt (ha.1.trans s.property.1),s.property.2.le⟩
  have hyR : Continuous (fun s : R => y s) :=
    continuousOn_iff_continuous_domRestrict.mp (hy.mono (fun s hs => ⟨ha.1.trans hs.1,hs.2⟩))
  have hstart : y s0=u s0 := hunique s0 ⟨le_of_lt (ha.1.trans hs0.1),hs0.2.le⟩ _
    (hroot s0 ⟨ha.1.trans hs0.1,hs0.2⟩ hs0.1.ne') h0.le
  have hright := CatalanCore.Uniform.Root.G239.Curve.sheet_eq_of_one_point
    (fun (s : R) z => Q s z) (fun (s : R) => v s) (fun (s : R) => u s)
    (fun (s : R) => y s) r ⟨s0,hs0⟩
    (hv.comp continuous_subtype_val) (hu.comp continuous_subtype_val) hyR
    (fun s => hinterior s (hR s))
    (fun s => hroot s ⟨ha.1.trans s.property.1,s.property.2⟩ s.property.1.ne')
    (fun s z hz hd => hunique s (hR s) z hz hd) hstart
  have hnode : y a=u a := by
    haveI := left_nhdsWithin_Ioo_neBot ha.2
    have hyAt := hy.continuousAt (isOpen_Ioo.mem_nhds ha)
    have hyLim := hyAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[Ioo a 1] a≤𝓝 a)
    have huLim := (hu.tendsto a).mono_left (nhdsWithin_le_nhds : 𝓝[Ioo a 1] a≤𝓝 a)
    have heq : u =ᶠ[𝓝[Ioo a 1] a] y := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hright ⟨s,hs⟩).symm
    exact tendsto_nhds_unique hyLim (huLim.congr' heq)
  let T := Ioo (0:ℝ) 1
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  have hyT : Continuous (fun s : T => y s) := continuousOn_iff_continuous_domRestrict.mp hy
  have hall := CatalanCore.Uniform.Root.G239.Curve.sheet_eq_of_one_point
    (fun (s : T) z => if s.val=a then z-u s else Q s z)
    (fun (s : T) => v s) (fun (s : T) => u s) (fun (s : T) => y s) r
    ⟨s0,⟨ha.1.trans hs0.1,hs0.2⟩⟩
    (hv.comp continuous_subtype_val) (hu.comp continuous_subtype_val) hyT
    (fun s => hinterior s (Ioo_subset_Icc_self s.property))
    (by
      intro s
      split_ifs with he
      · simpa [he,hnode]
      · exact hroot s s.property he)
    (by
      intro s z hz hd
      split_ifs at hz with he
      · exact sub_eq_zero.mp hz
      · exact hunique s (Ioo_subset_Icc_self s.property) z hz hd) hstart
  exact fun s hs => hall ⟨s,hs⟩

#print axioms sheet_eq_from_right_boundary_except
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
