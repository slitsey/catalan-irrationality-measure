module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholeMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.RealizedCurve

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
open Polynomial MeasureTheory Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem boundsCheck_representedCurve {bases : Powers} {width scale den : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} {lo hi : ℤ} (hp : Encodes width p P)
    (hs : 0<scale) (hd : 0<p.denominator.value bases)
    (hc : boundsCheck bases width scale p lo hi den=true) :
    (lo:ℝ)/(den:ℝ) ≤ (∫ s in (0:ℝ)..1, (representedCurve bases p P s).re) ∧
    (∫ s in (0:ℝ)..1, (representedCurve bases p P s).re) ≤ (hi:ℝ)/(den:ℝ) := by
  simpa only [representedCurve,← Complex.ofReal_natCast,Complex.div_ofReal_re] using
    boundsCheck_sound hp hs hd hc

 theorem boundsCheck_realCurve {bases : Powers} {width scale den : ℕ} {p : Poly}
    {f : ℂ → ℂ} {lo hi : ℤ} (hp : Realizes bases width p f)
    (hs : 0<scale) (hd : 0<p.denominator.value bases)
    (hc : boundsCheck bases width scale p lo hi den=true) (g : ℝ → ℂ)
    (hcoord : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 →
      (s:ℂ)=1/2+(z+z⁻¹)/4 → f z=g s) :
    (lo:ℝ)/(den:ℝ) ≤ (∫ s in (0:ℝ)..1, (g s).re) ∧
    (∫ s in (0:ℝ)..1, (g s).re) ≤ (hi:ℝ)/(den:ℝ) := by
  obtain ⟨P,hP,hf⟩ := hp
  have h := boundsCheck_representedCurve hP hs hd hc
  have heq (s : ℝ) (hss : s∈Icc (0:ℝ) 1) : representedCurve bases p P s=g s := by
    obtain ⟨z,hz,he⟩ := unitCircle_representation (a:=(0:ℝ)) (h:=(1:ℝ))
      (by norm_num) (by simpa using hss)
    have he' : (s:ℂ)=1/2+(z+z⁻¹)/4 := by simpa using he
    have hz' : ‖z⁻¹‖=1 := by simp [norm_inv,hz]
    have he'' : (s:ℂ)=1/2+(z⁻¹+(z⁻¹)⁻¹)/4 := by simpa only [inv_inv,add_comm] using he'
    rw [representedCurve_average hP hf s z hz he',hcoord s hss z hz he',hcoord s hss z⁻¹ hz' he'']
    ring
  have hi : (∫ s in (0:ℝ)..1, (representedCurve bases p P s).re)=
      (∫ s in (0:ℝ)..1, (g s).re) := by
    apply intervalIntegral.integral_congr
    intro s hss
    change (representedCurve bases p P s).re=(g s).re
    rw [heq s (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hss)]
  rw [hi] at h
  exact h

#print axioms boundsCheck_realCurve
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
