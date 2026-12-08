module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityStationary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.PrimitiveExtension

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem infinity_primitive_extension (d : Data) {Θ W K R : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W upper)
    (hder : ∀ w ∈ upper, HasDerivAt W (Θ w*zPrime d.η w) w)
    (hR : AnalyticAt ℂ R 0)
    (hKe : K =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => Θ (deck u)))
    (hKq : ∀ u : ℂ, K u = K 0+u^2*R u) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧
      B =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => W (deck u)-K 0*d.z u) := by
  let V : ℂ → ℂ := fun u => W (deck u)-K 0*d.z u
  have hd (u : ℂ) (hu : u ∈ upper) : HasDerivAt V
      ((Θ (deck u)-K 0)*zPrime d.η u) u := by
    have hz := hasDerivAt_projection d.ξ d.η hu
    have hzcomp := (hasDerivAt_projection d.ξ d.η (deck_mem_upper hu)).comp u (hasDerivAt_deck hu)
    have he : (fun v => d.z (deck v)) = d.z := funext (Data.z_deck d)
    change HasDerivAt (fun v => d.z (deck v)) _ u at hzcomp
    rw [he] at hzcomp
    have hc := hzcomp.unique hz
    have hh := ((hder _ (deck_mem_upper hu)).comp u (hasDerivAt_deck hu)).sub (hz.const_mul (K 0))
    change HasDerivAt V _ u at hh
    convert hh using 1
    rw [← hc]
    ring
  have hV : DifferentiableOn ℂ V upper := fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  apply extend_primitive_across_real 0 hV
    (F := fun u => ((d.η/2 : ℝ) : ℂ)*(1+u^2)*R u)
    ((analyticAt_const.mul (analyticAt_const.add (analyticAt_id.pow 2))).mul hR)
  filter_upwards [hKe,self_mem_nhdsWithin] with u hKu hu
  change deriv V u = _
  rw [(hd u hu).deriv,← hKu,hKq]
  have hu0 := upper_ne_zero hu
  simp only [add_sub_cancel_left,zPrime]
  field_simp
  <;> ring

#print axioms infinity_primitive_extension

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
