module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterPrimitive

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology

theorem cubic_leading_coefficient {V K : ℂ → ℂ} (hV : AnalyticAt ℂ V 0)
    (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hKd : deriv K 0 ≠ 0)
    (hd : deriv V =ᶠ[𝓝 (0 : ℂ)] (fun u => 2*u*K u)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      (fun u => V u-V 0) =ᶠ[𝓝 (0 : ℂ)] (fun u => u^3*g u) ∧
      3*g 0 = 2*deriv K 0 := by
  obtain ⟨g,hg,hg0,hgf⟩ := (hV.sub analyticAt_const).analyticOrderAt_eq_natCast.mp
    (cubic_order_of_phase hV hK hK0 hKd hd)
  have hge : (fun u => V u-V 0) =ᶠ[𝓝 (0 : ℂ)] (fun u => u^3*g u) := by
    filter_upwards [hgf] with u hu
    simpa only [Pi.sub_apply,sub_zero,smul_eq_mul] using hu
  obtain ⟨k,hk,hk0,hkf⟩ := hK.analyticOrderAt_eq_natCast.mp
    (hK.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hK0 hKd)
  have hke : K =ᶠ[𝓝 (0 : ℂ)] (fun u => u*k u) := by
    filter_upwards [hkf] with u hu
    simpa only [sub_zero,pow_one,smul_eq_mul] using hu
  have hkder : deriv K 0 = k 0 := by
    rw [hke.deriv_eq]
    have hh := ((hasDerivAt_id (0 : ℂ)).mul hk.differentiableAt.hasDerivAt).deriv
    change deriv (fun u : ℂ => u*k u) 0 = 1*k 0+0*deriv k 0 at hh
    simpa only [Pi.mul_apply,id_eq,one_mul,zero_mul,add_zero] using hh
  have hder : ∀ᶠ u in 𝓝 (0 : ℂ),
      deriv V u = 3*u^2*g u+u^3*deriv g u := by
    have he := hge.deriv
    filter_upwards [he,hV.eventually_analyticAt,hg.eventually_analyticAt] with u hu hvu hgu
    have hleft := hvu.differentiableAt.hasDerivAt.sub_const (V 0)
    have hright := ((hasDerivAt_id u).pow 3).mul hgu.differentiableAt.hasDerivAt
    change HasDerivAt (fun v : ℂ => v^3*g v)
      ((3 : ℂ)*u^(3-1)*1*g u+u^3*deriv g u) u at hright
    have hright' : HasDerivAt (fun v : ℂ => v^3*g v)
        (3*u^2*g u+u^3*deriv g u) u := by
      simpa only [Pi.mul_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one] using hright
    rw [hleft.deriv,hright'.deriv] at hu
    exact hu
  have he : (fun u => 3*g u+u*deriv g u) =ᶠ[𝓝[≠] (0 : ℂ)] (fun u => 2*k u) := by
    filter_upwards [hder.filter_mono nhdsWithin_le_nhds,hd.filter_mono nhdsWithin_le_nhds,
      hke.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hdu hku hune
    have hu0 : u ≠ 0 := hune
    have hh : u^2*(3*g u+u*deriv g u) = u^2*(2*k u) := by
      calc
        _ = deriv V u := by rw [hu]; ring
        _ = _ := by rw [hdu,hku]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hu0) hh
  have hval : 3*g 0 = 2*k 0 := by
    have hleft : ContinuousAt (fun u : ℂ => 3*g u+u*deriv g u) 0 :=
      (continuousAt_const.mul hg.continuousAt).add (continuousAt_id.mul hg.deriv.continuousAt)
    have hright : ContinuousAt (fun u : ℂ => 2*k u) 0 := continuousAt_const.mul hk.continuousAt
    have hh := tendsto_nhds_unique_of_eventuallyEq
      (hleft.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (hright.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) he
    simpa only [zero_mul,add_zero] using hh
  exact ⟨g,hg,hg0,hge,by rw [hkder]; exact hval⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
