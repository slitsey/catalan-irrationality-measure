module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheckSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem norm_residual_lt_of_scaled (A B J : ℂ) (r L : ℝ)
    (hr : 0≤r) (hL : 0<L) (hB : L≤‖J*B‖) (hA : ‖J*A‖<L*r/2) :
    ‖A/B‖<(1/2:ℝ)*r := by
  have hJB : J*B≠0 := norm_pos_iff.mp (hL.trans_le hB)
  have hJ : 0<‖J‖ := norm_pos_iff.mpr (mul_ne_zero_iff.mp hJB).1
  have hb : 0<‖B‖ := norm_pos_iff.mpr (mul_ne_zero_iff.mp hJB).2
  simp only [norm_mul] at hA hB
  rw [norm_div]
  apply (div_lt_iff₀ hb).2
  apply (mul_lt_mul_iff_left₀ hJ).mp
  nlinarith

theorem residual_strict_of_integer_certificate (S r k a b : ℕ)
    (hS : 0<S) (hr : 0<r) (hk : 1<k) (hb : k*b ≤ S) (ha : 2*r*k*a<(k-1)*S)
    (A B J : ℂ) (hA : ‖J*A‖≤(a:ℝ)/(S:ℝ)) (hB : ‖1-J*B‖≤(b:ℝ)/(S:ℝ)) :
    ‖A/B‖<(1/2:ℝ)*(1/(r:ℝ)) := by
  have hSr : (0:ℝ)<S := by exact_mod_cast hS
  have hrr : (0:ℝ)<r := by exact_mod_cast hr
  have hkr : (1:ℝ)<k := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by linarith
  have hb' : (k:ℝ)*(b:ℝ)≤(S:ℝ) := by exact_mod_cast hb
  have ha' : 2*(r:ℝ)*(k:ℝ)*(a:ℝ)<((k:ℝ)-1)*(S:ℝ) := by
    have hh : ((2*r*k*a:ℕ):ℝ)<(((k-1)*S:ℕ):ℝ) := by exact_mod_cast ha
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤k by omega),Nat.cast_one] using hh
  have hs := root_scalar_bounds (S:ℝ) (r:ℝ) (k:ℝ) a b 0 0 0 hSr hrr hkr hb' ha' (by
    simp only [mul_zero,zero_mul,add_zero]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hkr.le) hSr.le) (pow_nonneg hrr.le 3))
  have hdef := hB.trans hs.1
  have hL : 0<1-1/(k:ℝ) := by
    have hh : (1:ℝ)/(k:ℝ)<1 := (div_lt_iff₀ hk0).2 (by simpa using hkr)
    linarith
  have hlower : 1-1/(k:ℝ)≤‖J*B‖ := by
    have hh := norm_add_le (1-J*B) (J*B)
    rw [show (1-J*B)+(J*B)=(1:ℂ) by ring,norm_one] at hh
    linarith
  exact norm_residual_lt_of_scaled A B J (1/(r:ℝ)) (1-1/(k:ℝ)) (by positivity) hL hlower
    (hA.trans_lt hs.2.1)

theorem rootCheck_residual_strict_of_models {bases : Powers} {width scale : ℕ} {d : Normalized}
    {params : ParameterJets} {input : RootInput}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (ha2 : bases.a=2)
    (hcheck : rootCheck bases width scale d params input=true)
    (fs : List ((Fin 8 → ℝ) → ℂ → ℂ))
    (hm : List.Forall₂ (fun p f => Nonempty (p.Realizes 8 bases width scale f))
      (rootJets bases width scale d params input) fs)
    (η : Fin 8 → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1)
    (A B J : ℂ) (he0 : rootFunctionTerm fs 0 η z=J*A) (he1 : rootFunctionTerm fs 1 η z=1-J*B) :
    ‖A/B‖<(1/2:ℝ)*(1/(input.radiusDenominator:ℝ)) := by
  obtain ⟨_,_,_,_,_,_,_,hS,hr,hk,hbnd,hares,_⟩ := rootCheck_conditions hcheck
  obtain ⟨h0,h1,_⟩ := rootCheck_model_norms ha hb hc hd ha2 hcheck fs hm η hη z hz
  rw [he0] at h0
  rw [he1] at h1
  exact residual_strict_of_integer_certificate scale input.radiusDenominator input.inverseDenominator
    _ _ hS hr hk hbnd hares A B J h0 h1

#print axioms rootCheck_residual_strict_of_models
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
