module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootConditions
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootScalars

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem newton_bounds_of_integer_certificate (S r k a b c d e : ℕ)
    (hS : 0<S) (hr : 0<r) (hk : 1<k) (hb : k*b ≤ S)
    (ha : 2*r*k*a<(k-1)*S) (hder : 2*k*(2*c*r^2+3*d*r+4*e)≤(k-1)*S*r^3)
    (A B C D E J : ℂ)
    (hA : ‖J*A‖≤(a:ℝ)/(S:ℝ)) (hB : ‖1-J*B‖≤(b:ℝ)/(S:ℝ))
    (hC : ‖J*C‖≤(c:ℝ)/(S:ℝ)) (hD : ‖J*D‖≤(d:ℝ)/(S:ℝ))
    (hE : ‖J*E‖≤(e:ℝ)/(S:ℝ)) :
    B≠0 ∧ ‖A/B‖≤(1/2:ℝ)*(1/(r:ℝ)) ∧
      2*‖C‖*(1/(r:ℝ))+3*‖D‖*(1/(r:ℝ))^2+4*‖E‖*(1/(r:ℝ))^3≤(1/2:ℝ)*‖B‖ := by
  have hSr : (0:ℝ)<S := by exact_mod_cast hS
  have hrr : (0:ℝ)<r := by exact_mod_cast hr
  have hkr : (1:ℝ)<k := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by linarith
  have hb' : (k:ℝ)*(b:ℝ)≤(S:ℝ) := by exact_mod_cast hb
  have ha' : 2*(r:ℝ)*(k:ℝ)*(a:ℝ)<((k:ℝ)-1)*(S:ℝ) := by
    have hh : ((2*r*k*a:ℕ):ℝ)<(((k-1)*S:ℕ):ℝ) := by exact_mod_cast ha
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤k by omega),Nat.cast_one] using hh
  have hd' : 2*(k:ℝ)*(2*(c:ℝ)*(r:ℝ)^2+3*(d:ℝ)*(r:ℝ)+4*(e:ℝ))≤
      ((k:ℝ)-1)*(S:ℝ)*(r:ℝ)^3 := by
    have hh : ((2*k*(2*c*r^2+3*d*r+4*e):ℕ):ℝ)≤(((k-1)*S*r^3:ℕ):ℝ) := by exact_mod_cast hder
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_sub (show 1≤k by omega),Nat.cast_one] using hh
  have hs := root_scalar_bounds (S:ℝ) (r:ℝ) (k:ℝ) a b c d e hSr hrr hkr hb' ha' hd'
  have hdef := hB.trans hs.1
  have hL : 0<1-1/(k:ℝ) := by
    have hh : (1:ℝ)/(k:ℝ)<1 := (div_lt_iff₀ hk0).2 (by simpa using hkr)
    linarith
  have hlower : 1-1/(k:ℝ)≤‖J*B‖ := by
    have hh := norm_add_le (1-J*B) (J*B)
    rw [show (1-J*B)+(J*B)=(1:ℂ) by ring,norm_one] at hh
    linarith
  apply newton_bounds_of_scaled_coefficients A B C D E J (1/(r:ℝ)) (1-1/(k:ℝ))
    (by positivity) hL hlower (hA.trans hs.2.1.le)
  apply le_trans _ hs.2.2
  gcongr

#print axioms newton_bounds_of_integer_certificate
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
