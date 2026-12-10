module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholeIntegral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
open Polynomial MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem boundsCheck_sound {bases : Powers} {width scale den : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} {lo hi : ℤ} (hp : Encodes width p P)
    (hs : 0<scale) (hd : 0<p.denominator.value bases)
    (hc : boundsCheck bases width scale p lo hi den=true) :
    (lo:ℝ)/(den:ℝ) ≤
      (∫ s in (0:ℝ)..1,
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases:ℝ)) ∧
    (∫ s in (0:ℝ)..1,
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases:ℝ)) ≤
      (hi:ℝ)/(den:ℝ) := by
  have hc' : 0<den ∧ p.stateCheck width=true ∧
      lo*(scale:ℤ)≤lower bases width scale p*(den:ℤ) ∧
      (lower bases width scale p+(if p.cap=0 then 0 else 2*p.pole+1:ℕ))*(den:ℤ)≤hi*(scale:ℤ) :=
    of_decide_eq_true hc
  have hi' := packed_integral_bounds hp hc'.2.1 hs hd
  have hsr : (0:ℝ)<scale := by exact_mod_cast hs
  have hdr : (0:ℝ)<den := by exact_mod_cast hc'.1
  have hl : (lo:ℝ)*(scale:ℝ)≤(lower bases width scale p:ℝ)*(den:ℝ) := by
    exact_mod_cast hc'.2.2.1
  have hu : (upper bases width scale p:ℝ)*(den:ℝ)≤(hi:ℝ)*(scale:ℝ) := by
    have he : upper bases width scale p=lower bases width scale p+
        (if p.cap=0 then 0 else 2*p.pole+1:ℕ) := by
      by_cases h : p.cap=0 <;> simp [upper,h]
    rw [he]
    exact_mod_cast hc'.2.2.2
  exact ⟨((div_le_div_iff₀ hdr hsr).2 hl).trans hi'.1,
    hi'.2.trans ((div_le_div_iff₀ hsr hdr).2 hu)⟩

#print axioms boundsCheck_sound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
