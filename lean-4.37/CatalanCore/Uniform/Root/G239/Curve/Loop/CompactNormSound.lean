module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Representation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNorm

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

theorem quotient_upper_scaled (n d scale : ℕ) (hd : 0<d) (hs : 0<scale) :
    (n:ℝ)/(d:ℝ)≤(upperQuotient (n*scale) d:ℝ)/(scale:ℝ) := by
  have h := div_le_upperQuotient (n*scale) d hd
  apply (le_div_iff₀ (by exact_mod_cast hs)).2
  convert h using 1 <;> push_cast <;> ring

theorem Realizes.norm_le_normUpper {bases : Powers} {width scale : ℕ} {p : Poly}
    {f : ℂ → ℂ} (h : Realizes bases width p f)
    (hD : 0<p.denominator.value bases) (hs : 0<scale) (z : ℂ) (hz : ‖z‖=1) :
    ‖f z‖≤(p.normUpper bases scale:ℝ)/(scale:ℝ) :=
  (h.norm_le_cap z hz).trans (quotient_upper_scaled p.cap _ scale hD hs)

theorem Encodes.mass_read {width : ℕ} {p : Poly} {P : Polynomial GaussianInt}
    (hp : Encodes width p P) (hcheck : p.stateCheck width=true) :
    Kernel.signedMass width p.readDepth p.numerator=polynomialMass P := by
  have hh : 2<width ∧ 2*p.pole<2^p.readDepth ∧ p.cap<2^(width-2) := of_decide_eq_true hcheck
  rw [hp.numerator_eq]
  exact kernel_mass_polynomial width p.readDepth (by omega) P
    (hp.degree_le.trans_lt hh.2.1)
    (hp.mass_le.trans_lt (hh.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))

theorem Realizes.norm_le_massUpper {bases : Powers} {width scale : ℕ} {p : Poly}
    {f : ℂ → ℂ} (h : Realizes bases width p f)
    (hD : 0<p.denominator.value bases) (hs : 0<scale)
    (hcheck : p.stateCheck width=true) (z : ℂ) (hz : ‖z‖=1) :
    ‖f z‖≤(p.massUpper bases width scale:ℝ)/(scale:ℝ) := by
  by_cases hp0 : p.cap=0
  · rw [h.eq_zero_of_cap hp0 z hz]
    simp [Poly.massUpper,hp0]
  obtain ⟨P,hP,hf⟩ := h
  have hr := hP.mass_read hcheck
  have he := gaussian_eval_mass_range P (P.natDegree+1) (Nat.lt_succ_self _) z hz.le
  rw [← polynomialMass_range P (P.natDegree+1) (Nat.lt_succ_self _)] at he
  have hn : ‖f z‖≤(polynomialMass P:ℝ)/(p.denominator.value bases:ℝ) := by
    rw [hf z hz]
    simpa [polynomialValue,norm_div,norm_pow,hz] using
      div_le_div_of_nonneg_right he (by positivity : (0:ℝ)≤(p.denominator.value bases:ℝ))
  apply hn.trans
  simpa only [Poly.massUpper,hp0,↓reduceIte,hr] using
    quotient_upper_scaled (polynomialMass P) _ scale hD hs

#print axioms Realizes.norm_le_massUpper
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
