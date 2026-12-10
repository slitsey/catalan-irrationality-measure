module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Leaves
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseCode
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityMarked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityStationary
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open Complex Set Filter Topology CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
 theorem phaseInfinity_exp_square {D : ClassDRationalDesign} (a : NumbersAlgebra D) :
    (Complex.exp a.phaseValue)^2=1 := by
  obtain ⟨q,hm⟩ := infinityMatching_of_N1 a.data a.admissible a.N_degree a.discriminant_degree a.even_roots
  obtain ⟨A,B,hA,hA0,hB,hB0,hAe,hBe⟩ := infinity_ratio_extensions a.data a.admissible hm
  obtain ⟨K,hK,hKe⟩ := infinity_phase_extension a.data a.admissible hm a.phase_spec.1 a.phase_spec.2.1
  let Y : ℂ → ℂ := fun u => u^q*B u
  have hY : AnalyticAt ℂ Y 0 := (analyticAt_id.pow q).mul hB
  have hq := hm.q_two
  have hY0 : Y 0=0 := by simp [Y,zero_pow (by omega : q≠0)]
  have hid : (fun u => (A u)^2-(Y u)^2) =ᶠ[𝓝 (0:ℂ)] (fun _ => (1:ℂ)) := by
    apply analytic_upper_germ_eq ((hA.pow 2).sub (hY.pow 2)) analyticAt_const
    filter_upwards [hAe,hBe,self_mem_nhdsWithin] with u hAu hBu hu
    change A u^2-Y u^2=1
    rw [←hAu,show Y u=radicalRatio a.data u from hBu.symm]
    have hp := a.data.piValue_ne_zero a.admissible.η_pos hu
    rw [numeratorRatio,radicalRatio,div_pow,div_pow,neg_sq,a.data.y_sq a.admissible hu]
    rw [a.data.piValue_sq]
    have he : CoverAux.eval a.data.E (a.data.z u)≠0 := by
      rw [←a.data.piValue_sq]
      exact pow_ne_zero 2 hp
    field_simp
    ring
  have hex : (fun u => Complex.exp (K u)) =ᶠ[𝓝 (0:ℂ)] (fun u => A u+Y u) := by
    apply analytic_upper_germ_eq hK.cexp' (hA.add hY)
    filter_upwards [hKe,hAe,hBe,self_mem_nhdsWithin] with u hKu hAu hBu hu
    change Complex.exp (K u)=A u+Y u
    rw [hKu,a.phase_spec.2.1 _ (deck_mem_upper hu),←hAu,show Y u=radicalRatio a.data u from hBu.symm]
    simp only [Data.phaseExp,Data.z_deck,Data.y_deck,Data.piValue_deck,numeratorRatio,radicalRatio,add_div]
  have hk0 : K 0=a.phaseValue := infinity_phase_value a.data a.admissible a.N_degree
    a.discriminant_degree a.even_roots a.phase_spec.1 a.phase_spec.2.2.1 a.phase_spec.2.1 hK hKe
  have h₁ := hid.eq_of_nhds
  have h₂ := hex.eq_of_nhds
  simp only [hY0,zero_pow,sub_zero,add_zero,hk0] at h₁ h₂
  rw [h₂]
  norm_num at h₁
  rcases h₁ with hh|hh <;> rw [hh] <;> norm_num
 theorem phaseInfinity_discrete {D : ClassDRationalDesign} (a : NumbersAlgebra D) :
    a.phaseValue.re=0 ∧ ∃ m : ℤ,a.phaseValue.im=(m:ℝ)*Real.pi/2 := by
  have hs := phaseInfinity_exp_square a
  have hf : (Complex.exp a.phaseValue-1)*(Complex.exp a.phaseValue+1)=0 := by
    calc _=(Complex.exp a.phaseValue)^2-1 := by ring
         _=0 := by rw [hs]; ring
  have hn : ‖Complex.exp a.phaseValue‖=1 := by
    rcases mul_eq_zero.mp hf with hh|hh
    · rw [sub_eq_zero.mp hh,norm_one]
    · have hh' : Complex.exp a.phaseValue= -1 := eq_neg_of_add_eq_zero_left hh
      rw [hh',norm_neg,norm_one]
  have hre : a.phaseValue.re=0 := by
    apply Real.exp_injective
    simpa only [Complex.norm_exp,Real.exp_zero] using hn
  have him : Real.sin a.phaseValue.im=0 := by
    rcases mul_eq_zero.mp hf with hh|hh
    · have hi := congrArg Complex.im (sub_eq_zero.mp hh)
      simpa only [Complex.exp_im,hre,Real.exp_zero,one_mul,Complex.one_im] using hi
    · have hi := congrArg Complex.im (eq_neg_of_add_eq_zero_left hh)
      simpa only [Complex.exp_im,hre,Real.exp_zero,one_mul,Complex.neg_im,Complex.one_im,neg_zero] using hi
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp him
  refine ⟨hre,2*k,?_⟩
  rw [←hk]
  push_cast
  ring
 theorem phase_mark_of_filter {D : ClassDRationalDesign} (a : NumbersAlgebra D)
    (theta pi : RatInterval) (ht : theta.Contains a.phaseValue.im) (hp : pi.Contains Real.pi)
    (hc : phaseCodeCheck theta pi 2=true) : a.phaseValue=(Real.pi:ℂ)*I := by
  obtain ⟨hre,hdisc⟩ := phaseInfinity_discrete a
  have him := phaseCodeCheck_sound theta pi 2 ht hp hdisc hc
  apply Complex.ext
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero] using hre
  · simpa only [Int.cast_ofNat,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero] using him
#print axioms phaseInfinity_discrete
#print axioms phase_mark_of_filter
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box


