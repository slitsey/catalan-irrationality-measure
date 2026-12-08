module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CubicRootChoice
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointGeometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- A regular cubic clock at i conjugates the cover deck map to parameter negation. -/
theorem deck_clock_near_tip {v W : ℂ → ℂ} {c : ℂ}
    (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = I) (hvd : deriv v 0 ≠ 0) (hc : c ≠ 0)
    (hclock : ∀ᶠ ζ in 𝓝 (0 : ℂ), W (v ζ) = c*ζ^3)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), deck (v ζ) = v (-ζ) := by
  have hs := hv.hasStrictDerivAt
  let g := hs.localInverse v (deriv v 0) 0 hvd
  have hleft : ∀ᶠ ζ in 𝓝 (0 : ℂ), g (v ζ) = ζ := hs.eventually_left_inverse hvd
  have hright : ∀ᶠ w in 𝓝 I, v (g w) = w := by simpa only [hv0] using hs.eventually_right_inverse hvd
  have hg0 : g I = 0 := by simpa only [hv0] using Filter.EventuallyEq.eq_of_nhds hleft
  have hgd : HasDerivAt g (deriv v 0)⁻¹ I := by simpa only [hv0] using (hs.to_localInverse hvd).hasDerivAt
  have hdeck : HasDerivAt deck (-1) I := by
    change HasDerivAt (fun w : ℂ => -w⁻¹) (-1) I
    convert! (hasDerivAt_inv I_ne_zero).neg using 1 <;> simp [I_sq]
  let u : ℂ → ℂ := fun ζ => g (deck (v ζ))
  have hu0 : u 0 = 0 := by simp only [u,hv0,deck_I,hg0]
  have hvc : HasDerivAt v (deriv v 0) 0 := hv.differentiableAt.hasDerivAt
  have hdc : HasDerivAt (fun ζ => deck (v ζ)) (-1 * deriv v 0) 0 := by
    have hh := (show HasDerivAt deck (-1) (v 0) by rw [hv0]; exact hdeck).comp 0 hvc
    simpa only [Function.comp_def] using hh
  have hud : HasDerivAt u (-1) 0 := by
    have hh := (show HasDerivAt g (deriv v 0)⁻¹ (deck (v 0)) by rw [hv0,deck_I]; exact hgd).comp 0 hdc
    convert hh using 1
    · rfl
    · field_simp
  have huc : Tendsto u (𝓝 (0 : ℂ)) (𝓝 0) := by simpa only [hu0] using hud.continuousAt.tendsto
  have hdlim : Tendsto (fun ζ => deck (v ζ)) (𝓝 (0 : ℂ)) (𝓝 I) := by
    simpa only [hv0,deck_I] using hdc.continuousAt.tendsto
  have hupp : ∀ᶠ ζ in 𝓝 (0 : ℂ), v ζ ∈ upper :=
    hv.continuousAt.preimage_mem_nhds (upper_open.mem_nhds (by simp [hv0,upper]))
  have hcub : ∀ᶠ ζ in 𝓝 (0 : ℂ), u ζ^3 = -ζ^3 := by
    filter_upwards [hclock,huc.eventually hclock,hdlim.eventually hright,hupp] with ζ hζ hu hr hi
    apply mul_left_cancel₀ hc
    calc
      c*(u ζ)^3 = W (v (u ζ)) := hu.symm
      _ = W (deck (v ζ)) := by rw [show v (u ζ) = deck (v ζ) from hr]
      _ = -W (v ζ) := hodd _ hi
      _ = c*(-ζ^3) := by rw [hζ]; ring
  have hneg := negative_cube_root_of_deriv hud hu0 hcub
  filter_upwards [hneg,hdlim.eventually hright] with ζ hn hr
  change v (g (deck (v ζ))) = deck (v ζ) at hr
  change u ζ = -ζ at hn
  change v (u ζ) = deck (v ζ) at hr
  rw [hn] at hr
  exact hr.symm

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.deck_clock_near_tip
