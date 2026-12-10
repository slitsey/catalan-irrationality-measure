module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Representation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Symmetric

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def representedCurve (bases : Powers) (p : Poly) (P : Polynomial GaussianInt)
    (s : ℝ) : ℂ :=
  Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s/(p.denominator.value bases:ℂ)

 theorem representedCurve_average {bases : Powers} {width : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} {f : ℂ → ℂ} (hp : Encodes width p P)
    (hf : ∀ z : ℂ, ‖z‖=1 → f z=polynomialValue bases p P z)
    (s : ℝ) (z : ℂ) (hz : ‖z‖=1)
    (he : (s:ℂ)=1/2+(z+z⁻¹)/4) :
    representedCurve bases p P s=(f z+f z⁻¹)/2 := by
  have hz0 : z≠0 := by intro h; simpa [h] using hz
  have hi : ‖z⁻¹‖=1 := by simp [norm_inv,hz]
  have he' : (s:ℂ)=(0:ℚ)+(1:ℚ)/2+(1:ℚ)*(z+z⁻¹)/4 := by simpa using he
  have hdeg : P.natDegree<2*p.pole+1 := hp.degree_le.trans_lt (Nat.lt_succ_self _)
  rw [representedCurve,Packed.polynomialCurve_average P (2*p.pole+1) 0 p.pole hdeg
    0 1 (by norm_num) s z hz0 he',hf z hz,hf z⁻¹ hi]
  simp only [polynomialValue,pow_zero,div_one,div_eq_mul_inv]
  ring

 theorem average_error_bound {f c l : ℂ → ℂ} {g C L : ℂ} {r : ℝ}
    (z : ℂ) (hg : f z=g) (hgi : f z⁻¹=g)
    (hc : C=(c z+c z⁻¹)/2) (hl : L=(l z+l z⁻¹)/2)
    (h0 : ‖f z-c z-l z‖≤r) (h1 : ‖f z⁻¹-c z⁻¹-l z⁻¹‖≤r) :
    ‖g-C-L‖≤r := by
  have heq : g-C-L=((f z-c z-l z)+(f z⁻¹-c z⁻¹-l z⁻¹))/2 := by
    rw [hg,hgi,hc,hl]
    ring
  rw [heq,norm_div]
  norm_num only [Complex.norm_ofNat]
  have hh := (norm_add_le _ _).trans (add_le_add h0 h1)
  linarith

#print axioms representedCurve_average
#print axioms average_error_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
