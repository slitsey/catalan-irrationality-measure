module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.BoundaryLimits
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.EndpointBounds
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Filter Topology RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem node_value_from_half_limit (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbU : input.approximation.bits=0) (hbJ : input.inverse.bits=0) (htrans : input.transformed=true)
    (t : NodeParameter) (r : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ r {z : ℂ | 0<z.im})
    (hq : ∀ z, 0<z.im → (familyData t).G (r z) z=0)
    (L centre : ℂ)
    (hlim : Tendsto (fun s : ℝ => r (cubicPath (familyData t).w s)) (𝓝[>] 0) (𝓝 L))
    (hclose : ‖L-centre‖≤3/1000000)
    (hanchor : ‖nodeYwCentre-(1/2:ℂ)*inputFunction input.approximation 0-centre‖≤1/1000000)
    (hrad : input.radiusDenominator=1000) : r (familyData t).w=(familyData t).yw := by
  let E := (L-(familyData t).yw)/(-1/2:ℂ)-inputFunction input.approximation 0
  have hE : ‖E‖≤1/100000 := by
    have he : E=(-2:ℂ)*((L-centre)-
        (nodeYwCentre-(1/2:ℂ)*inputFunction input.approximation 0-centre)+
        (nodeYwCentre-(familyData t).yw)) := by dsimp only [E]; ring
    rw [he,norm_mul]
    norm_num only [norm_neg,Complex.norm_ofNat]
    have hh := norm_add_le ((L-centre)-(nodeYwCentre-(1/2:ℂ)*inputFunction input.approximation 0-centre))
      (nodeYwCentre-(familyData t).yw)
    have hh' := norm_sub_le (L-centre) (nodeYwCentre-(1/2:ℂ)*inputFunction input.approximation 0-centre)
    have hy := family_yw_centre_small t
    rw [norm_sub_rev] at hy
    nlinarith
  have hcoord : Tendsto (fun s : ℝ => ((s-1/2:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (-1/2:ℂ)) := by
    have hh : Continuous (fun s : ℝ => ((s-1/2:ℝ):ℂ)) := by fun_prop
    convert (hh.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0) using 1 <;> norm_num
  have ht : Tendsto (fun s : ℝ =>
      ‖(r (cubicPath (familyData t).w s)-(familyData t).yw)/((s-1/2:ℝ):ℂ)-inputFunction input.approximation s‖)
      (𝓝[>] 0) (𝓝 ‖E‖) := by
    exact (((hlim.sub_const _).div hcoord (by norm_num)).sub
      (((inputFunction_continuous input.approximation).tendsto 0).mono_left nhdsWithin_le_nhds)).norm
  have hev := ht.eventually (gt_mem_nhds (show ‖E‖<(1:ℝ)/1000 by linarith))
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s∈Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨s,hs,hd⟩ := (hi.and hev).exists
  have hup (s : ℝ) (hs : s∈Ioo (0:ℝ) (1/2)) : 0<(cubicPath (familyData t).w s).im :=
    cubicPath_im_pos (familyData t).w (familyData_im t) s ⟨hs.1,by linarith [hs.2]⟩
  apply node_value_of_transformed_identification t r
    ((ha (familyData t).w (by change 0<(familyData t).w.im; linarith [familyData_im t])).continuousAt)
  apply transformed_path_identification input hcheck hbU hbJ htrans t r
    (ha.continuousOn.comp (cubicPath_continuous _).continuousOn (fun s hs => hup s hs))
    (fun s hs => hq _ (hup s hs)) s hs
  simpa only [hrad,Nat.cast_ofNat] using hd.le
#print axioms node_value_from_half_limit
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
