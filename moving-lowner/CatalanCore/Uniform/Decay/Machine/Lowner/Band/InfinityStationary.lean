module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityPhase

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem infinity_phase_quadratic (d : Data) (h : d.Admissible) {n q : ℕ}
    (hm : InfinityMatching d n q) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    ∃ K R : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ AnalyticAt ℂ R 0 ∧
      K =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => Θ (deck u)) ∧
      ∀ u : ℂ, K u = K 0 + u^2*R u := by
  obtain ⟨A,B,hA,hA0,hB,hB0,hAe,hBe⟩ := infinity_ratio_extensions d h hm
  obtain ⟨K,hK,hKe⟩ := infinity_phase_extension d h hm hΘ hexp
  let Y : ℂ → ℂ := fun u => u^q*B u
  have hY : AnalyticAt ℂ Y 0 := (analyticAt_id.pow q).mul hB
  have hq := hm.q_two
  have hY0 : Y 0 = 0 := by simp [Y,zero_pow (by omega : q ≠ 0)]
  have hYd : HasDerivAt Y 0 0 := by
    have hh := ((hasDerivAt_id (0 : ℂ)).pow q).mul hB.differentiableAt.hasDerivAt
    change HasDerivAt (fun u : ℂ => u^q*B u)
      ((q : ℂ)*0^(q-1)*1*B 0+0^q*deriv B 0) 0 at hh
    simpa only [zero_pow (by omega : q ≠ 0),zero_pow (by omega : q-1 ≠ 0),
      mul_zero,zero_mul,zero_add] using hh
  have hid : (fun u => (A u)^2-(Y u)^2) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    apply analytic_upper_germ_eq ((hA.pow 2).sub (hY.pow 2)) analyticAt_const
    filter_upwards [hAe,hBe,self_mem_nhdsWithin] with u hAu hBu hu
    change A u^2-Y u^2 = 1
    rw [← hAu,show Y u = radicalRatio d u from hBu.symm]
    have hp := d.piValue_ne_zero h.η_pos hu
    rw [numeratorRatio,radicalRatio,div_pow,div_pow,neg_sq,d.y_sq h hu]
    rw [d.piValue_sq]
    have he : CoverAux.eval d.E (d.z u) ≠ 0 := by
      rw [← d.piValue_sq]; exact pow_ne_zero 2 hp
    field_simp
    ring
  have hAd : deriv A 0 = 0 := by
    have hh := (((hA.differentiableAt.hasDerivAt.pow 2).sub (hYd.pow 2)).congr_of_eventuallyEq hid.symm).deriv
    simp only [deriv_const, hY0, pow_one,mul_zero,sub_zero] at hh
    have hh' : 2*A 0*deriv A 0 = 0 := by simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using hh.symm
    exact (mul_eq_zero.mp hh').resolve_left (mul_ne_zero (by norm_num) hA0)
  have hex : (fun u => Complex.exp (K u)) =ᶠ[𝓝 (0 : ℂ)] (fun u => A u+Y u) := by
    apply analytic_upper_germ_eq hK.cexp' (hA.add hY)
    filter_upwards [hKe,hAe,hBe,self_mem_nhdsWithin] with u hKu hAu hBu hu
    change Complex.exp (K u) = A u+Y u
    rw [hKu,hexp _ (deck_mem_upper hu),← hAu,show Y u = radicalRatio d u from hBu.symm]
    simp only [Data.phaseExp,Data.z_deck,Data.y_deck,Data.piValue_deck,
      numeratorRatio,radicalRatio,add_div]
  have hKd : deriv K 0 = 0 := by
    have hh := (hK.differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq hex.symm).deriv
    have hr := (hA.differentiableAt.hasDerivAt.add hYd).deriv
    change deriv (fun u => A u+Y u) 0 = deriv A 0+0 at hr
    rw [hAd,zero_add] at hr
    rw [hr] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨R,hR,hRe⟩ := analytic_quadratic_remainder hK hKd
  exact ⟨K,R,hK,hR,hKe,hRe⟩

#print axioms infinity_phase_quadratic

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
