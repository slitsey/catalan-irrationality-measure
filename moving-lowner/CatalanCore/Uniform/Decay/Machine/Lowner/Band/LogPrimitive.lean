module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.LogGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PrimitiveLimit
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Removable

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

noncomputable def projectionFactor (d : Data) (j : ℝ) (w : ℂ) : ℂ :=
  ((d.η/2 : ℝ) : ℂ)*(1+(w*(j : ℂ))⁻¹)

theorem projection_difference_factor (d : Data) {j : ℝ} (hj : j ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    d.z w-d.z (j : ℂ) = (w-j)*projectionFactor d j w := by
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  simp only [Data.z,projection,projectionFactor]
  field_simp
  <;> ring

theorem projectionFactor_continuousAt (d : Data) {j : ℝ} (hj : j ≠ 0) :
    ContinuousAt (projectionFactor d j) (j : ℂ) := by
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  exact continuousAt_const.mul (continuousAt_const.add
    ((continuousAt_id.mul continuousAt_const).inv₀ (mul_ne_zero hjc hjc)))

noncomputable def logProjectionPrimitive (d : Data) (j : ℝ) (w : ℂ) : ℂ :=
  (d.z w-d.z (j : ℂ))*Complex.log (w-j)

theorem logProjectionPrimitive_continuousAt (d : Data) {j : ℝ} (hj : j ≠ 0) :
    ContinuousAt (logProjectionPrimitive d j) (j : ℂ) := by
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  have hl : ContinuousAt (fun w : ℂ => (w-j)*Complex.log (w-j)) (j : ℂ) := by
    apply ContinuousAt.comp (f := fun w : ℂ => w-(j : ℂ))
      (g := fun z : ℂ => z*Complex.log z)
    · simpa only [sub_self] using Trace.continuousAt_mul_log_zero
    · exact continuousAt_id.sub continuousAt_const
  apply ((projectionFactor_continuousAt d hj).mul hl).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hjc] with w hw
  change (d.z w-d.z (j : ℂ))*Complex.log (w-j) =
    projectionFactor d j w*((w-j)*Complex.log (w-j))
  rw [projection_difference_factor d hj hw]
  ring

theorem logProjectionPrimitive_hasDerivAt (d : Data) {j : ℝ} (hj : j ≠ 0)
    {w : ℂ} (hw : w ∈ upper) :
    HasDerivAt (logProjectionPrimitive d j)
      (zPrime d.η w*Complex.log (w-j)+projectionFactor d j w) w := by
  have hs : w-(j : ℂ) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using ne_of_gt hw
  have hwj := Complex.slitPlane_ne_zero hs
  have hh := ((hasDerivAt_projection d.ξ d.η hw).sub_const (d.z (j : ℂ))).mul
    (((hasDerivAt_id w).sub_const (j : ℂ)).clog hs)
  convert hh using 1
  · rfl
  · simp only [id_eq,one_div]
    change zPrime d.η w*Complex.log (w-j)+projectionFactor d j w =
      zPrime d.η w*Complex.log (w-j)+(d.z w-d.z (j : ℂ))*(w-j)⁻¹
    rw [projection_difference_factor d hj (upper_ne_zero hw)]
    field_simp
    <;> ring

theorem logarithmic_primitive_limit (d : Data) {Θ W K : ℂ → ℂ} {j : ℝ}
    (hj : j ≠ 0) (hW : DifferentiableOn ℂ W upper) (hK : ContinuousAt K (j : ℂ))
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) (a : ℂ)
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), Θ w = a*Complex.log (w-j)+K w) :
    ∃ v : ℂ, Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  let V : ℂ → ℂ := fun w => W w-a*logProjectionPrimitive d j w
  let F : ℂ → ℂ := fun w => K w*zPrime d.η w-a*projectionFactor d j w
  have hV : DifferentiableOn ℂ V upper := by
    intro w hw
    exact ((hW.differentiableAt (upper_open.mem_nhds hw)).sub
      ((logProjectionPrimitive_hasDerivAt d hj hw).const_mul a).differentiableAt).differentiableWithinAt
  have hF : ContinuousAt F (j : ℂ) :=
    (hK.mul (zPrime_analytic_real d.η hj).continuousAt).sub
      (continuousAt_const.mul (projectionFactor_continuousAt d hj))
  have hVF : deriv V =ᶠ[𝓝[upper] (j : ℂ)] F := by
    filter_upwards [he,self_mem_nhdsWithin] with w hew hw
    have hd := ((hW.differentiableAt (upper_open.mem_nhds hw)).hasDerivAt.sub
      ((logProjectionPrimitive_hasDerivAt d hj hw).const_mul a)).deriv
    change deriv V w = deriv W w-a*(zPrime d.η w*Complex.log (w-j)+projectionFactor d j w) at hd
    change deriv V w = F w
    rw [hd,hder w hw,hew]
    dsimp only [F]
    ring
  obtain ⟨v,hv⟩ := primitive_limit_of_continuous_differential j hV hF hVF
  have hP : Tendsto (fun w => a*logProjectionPrimitive d j w) (𝓝[upper] (j : ℂ))
      (𝓝 (a*logProjectionPrimitive d j j)) :=
    ((logProjectionPrimitive_continuousAt d hj).tendsto.mono_left nhdsWithin_le_nhds).const_mul a
  refine ⟨v+a*logProjectionPrimitive d j j,?_⟩
  convert hv.add hP using 1
  funext w
  dsimp only [V]
  ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
