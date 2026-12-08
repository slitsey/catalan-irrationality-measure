module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityMarked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.FourEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.InfiniteEnd

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem infinity_end_models_of_N1 (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper)
    (hder : ∀ w ∈ upper, HasDerivAt W (Θ w*zPrime d.η w) w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hmark : phaseInfinityValue d = (Real.pi : ℂ)*I) : InfinityEndModels W := by
  obtain ⟨R,B,hR,hB,hRe,hBe⟩ := infinity_marked_germs d h hN hD hr hΘ hΘ0 hexp hW hder hmark
  let G : ℂ → ℂ := fun u => (Real.pi : ℂ)*I*projectionScaled d.ξ d.η u+u*B u
  have hG : AnalyticAt ℂ G 0 :=
    ((analyticAt_const.mul analyticAt_const).mul (projectionScaled_analytic d)).add (analyticAt_id.mul hB)
  have hG0 : G 0 ≠ 0 := by
    change (Real.pi : ℂ)*I*projectionScaled d.ξ d.η 0+0*B 0 ≠ 0
    rw [zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
      (projectionScaled_zero_ne d h.η_pos)
  have he : (fun u => W (deck u)) =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => G u/u) := by
    filter_upwards [hBe,self_mem_nhdsWithin] with u hu huu
    change W (deck u)-(Real.pi : ℂ)*I*d.z u = B u at hu
    have hs := projectionScaled_eq d.ξ d.η (upper_ne_zero huu)
    change projectionScaled d.ξ d.η u = u*d.z u at hs
    change W (deck u) = ((Real.pi : ℂ)*I*projectionScaled d.ξ d.η u+u*B u)/u
    rw [hs]
    apply (eq_div_iff (upper_ne_zero huu)).mpr
    change W (deck u)*u = _
    linear_combination u*hu
  have hi := infinity_sphere_end hG hG0 he
  have hz : W =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => (-G u)/u) := by
    filter_upwards [he,self_mem_nhdsWithin] with u hu huu
    rw [hodd u huu] at hu
    change W u = -G u/u
    rw [neg_div]
    linear_combination -hu
  have hzero := zero_sphere_end hG.neg (neg_ne_zero.mpr hG0) hz
  exact ⟨hi.1,hzero.1,hi.2,hzero.2⟩

#print axioms infinity_end_models_of_N1

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
