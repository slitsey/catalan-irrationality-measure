module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Residual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralCoordinates
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial Complex Set
 theorem normalized_signed_sum (P : Polynomial GaussianInt) (N bits pole : ℕ) (hdeg : P.natDegree<N) (u : ℂ) (hu : u≠0) :
    P.eval₂ GaussianInt.toComplex u/(2^bits:ℂ)/u^pole=
      ∑i:Fin N,(GaussianInt.toComplex (P.coeff i.val)/(2^bits:ℂ))*u^((i.val:ℤ)-(pole:ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range' GaussianInt.toComplex hdeg]
  rw [Finset.sum_div,Finset.sum_div]
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ => GaussianInt.toComplex (P.coeff i)*u^i/(2^bits:ℂ)/u^pole) N]
  apply Finset.sum_congr rfl
  intro i hi
  rw [zpow_sub₀ hu,zpow_natCast,zpow_natCast]
  ring
 noncomputable def polynomialCurve (P : Polynomial GaussianInt) (N bits pole : ℕ) (a h : ℚ) (t : ℝ) : ℂ :=
  ∑i:Fin N,(GaussianInt.toComplex (P.coeff i.val)/(2^bits:ℂ))*
    (chebyshevOn (a:ℝ) (h:ℝ) (((i.val:ℤ)-(pole:ℤ)).natAbs) t:ℂ)
 noncomputable def polynomialIntegral (P : Polynomial GaussianInt) (N bits pole : ℕ) (h : ℚ) : ℂ :=
  ∑i:Fin N,(GaussianInt.toComplex (P.coeff i.val)/(2^bits:ℂ))*
    (((h:ℝ)/2*((1+(-1:ℝ)^(((i.val:ℤ)-(pole:ℤ)).natAbs))/(1-(((i.val:ℤ)-(pole:ℤ)).natAbs:ℝ)^2)):ℝ):ℂ)
 theorem integral_polynomialCurve (P : Polynomial GaussianInt) (N bits pole : ℕ) (a h : ℚ) (hh : h≠0) :
    (∫t in (a:ℝ)..((a+h:ℚ):ℝ),polynomialCurve P N bits pole a h t)=polynomialIntegral P N bits pole h := by
  rw [Rat.cast_add]
  exact integral_chebyshev_sum Finset.univ (fun i:Fin N=>GaussianInt.toComplex (P.coeff i.val)/(2^bits:ℂ))
    (fun i=>((i.val:ℤ)-(pole:ℤ)).natAbs) (a:ℝ) (h:ℝ) (Rat.cast_ne_zero.mpr hh)
 theorem basis_coordinate_int (a h : ℚ) (hh : h≠0) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) (k : ℤ) :
    (chebyshevOn (a:ℝ) (h:ℝ) k.natAbs t:ℂ)=(u^k+u^(-k))/2 := by
  have he' : (t:ℂ)=((a:ℝ):ℂ)+((h:ℝ):ℂ)/2+((h:ℝ):ℂ)*(u+u⁻¹)/4 := by simpa only [Complex.ofReal_ratCast] using he
  rw [chebyshevOn_coordinate (a:ℝ) (h:ℝ) t (Rat.cast_ne_zero.mpr hh) u hu he',
    ←chebyshev_laurent u hu,chebyshev_laurent_int u hu k]
 theorem polynomialCurve_average (P : Polynomial GaussianInt) (N bits pole : ℕ) (hdeg : P.natDegree<N)
    (a h : ℚ) (hh : h≠0) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    polynomialCurve P N bits pole a h t=
      (P.eval₂ GaussianInt.toComplex u/(2^bits:ℂ)/u^pole+
       P.eval₂ GaussianInt.toComplex u⁻¹/(2^bits:ℂ)/(u⁻¹)^pole)/2 := by
  have hu' := normalized_signed_sum P N bits pole hdeg u hu
  have hi' := normalized_signed_sum P N bits pole hdeg u⁻¹ (inv_ne_zero hu)
  simp only [inv_zpow'] at hi'
  simp only [polynomialCurve]
  simp_rw [basis_coordinate_int a h hh t u hu he]
  simp only [←mul_div_assoc,mul_add]
  rw [←Finset.sum_div,Finset.sum_add_distrib,←hu',←hi']
 theorem polynomialCurve_matches (P : Polynomial GaussianInt) (N bits pole : ℕ) (hdeg : P.natDegree<N)
    (a h : ℚ) (hh : 0<h) (g : ℝ→ℂ)
    (hg : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),∀u:ℂ,‖u‖=1→
      (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4→P.eval₂ GaussianInt.toComplex u/(2^bits:ℂ)/u^pole=g t) :
    ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),polynomialCurve P N bits pole a h t=g t := by
  intro t ht
  obtain ⟨u,hu,he⟩ := unitCircle_representation (a:=(a:ℝ)) (h:=(h:ℝ)) (Rat.cast_pos.mpr hh)
    (by simpa only [Rat.cast_add] using ht)
  have he' : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4 := by simpa only [Complex.ofReal_ratCast] using he
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  rw [polynomialCurve_average P N bits pole hdeg a h hh.ne' t u hu0 he',hg t ht u hu he',
    hg t ht u⁻¹ (by simp [norm_inv,hu]) (by simpa only [inv_inv,add_comm] using he')]
  ring
 theorem integral_of_coordinate_polynomial (P : Polynomial GaussianInt) (N bits pole : ℕ) (hdeg : P.natDegree<N)
    (a h : ℚ) (hh : 0<h) (g : ℝ→ℂ)
    (hg : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),∀u:ℂ,‖u‖=1→
      (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4→P.eval₂ GaussianInt.toComplex u/(2^bits:ℂ)/u^pole=g t) :
    (∫t in (a:ℝ)..((a+h:ℚ):ℝ),g t)=polynomialIntegral P N bits pole h := by
  have hab : (a:ℝ)≤((a+h:ℚ):ℝ) := by exact_mod_cast (le_add_of_nonneg_right hh.le : a≤a+h)
  have he := polynomialCurve_matches P N bits pole hdeg a h hh g hg
  rw [intervalIntegral.integral_congr (g:=polynomialCurve P N bits pole a h)
    (fun t ht=>by rw [uIcc_of_le hab] at ht; exact (he t ht).symm)]
  exact integral_polynomialCurve P N bits pole a h hh.ne'
#print axioms normalized_signed_sum
#print axioms polynomialCurve_average
#print axioms integral_polynomialCurve
#print axioms integral_of_coordinate_polynomial
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
