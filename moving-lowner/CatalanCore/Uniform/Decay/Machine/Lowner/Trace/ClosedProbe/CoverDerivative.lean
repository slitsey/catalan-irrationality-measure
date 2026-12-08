module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Rational
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Mark
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.CoverLog
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.RationalDerivative
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set

namespace ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple

 theorem y_formula (p : Parameters) (v : Coordinates) (ε : ℝ) (w : ℂ) :
    (coverData p v ε).y w = (Real.sqrt v.A:ℂ) * (ε:ℂ) * ((coverData p v ε).z w-(v.s:ℂ)) * CoverAux.tipRoot v.eta w := by
  have hs : Complex.sqrt ((coverData p v ε).z w-(v.s:ℂ)) ^ 2 = (coverData p v ε).z w-(v.s:ℂ) := by simp [Complex.sqrt]
  simp only [CoverAux.Data.y,coverData,CoverAux.eval_C,CoverAux.eval,Polynomial.map_one,
    Polynomial.eval_one,Polynomial.map_C,Polynomial.eval_C,CoverAux.Data.realRoots,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,one_mul]
  change (Real.sqrt v.A:ℂ)*(ε:ℂ)*CoverAux.tipRoot v.eta w*
    (Complex.sqrt ((coverData p v ε).z w-(v.s:ℂ))*Complex.sqrt ((coverData p v ε).z w-(v.s:ℂ))) = _
  rw [← pow_two,hs]
  dsimp only [CoverAux.Data.z,coverData]
  ring

 theorem cover_deriv_off_tip (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (ε : ℝ)
    (hε : ε ≠ 0) (had : (coverData p v ε).Admissible) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w ∈ CoverAux.upper, Complex.exp (Θ w) = (coverData p v ε).phaseExp w)
    {w : ℂ} (hw : w ∈ CoverAux.upper) (hi : w ≠ I) :
    deriv Θ w = phaseDifferential v.xi v.eta p.charges w := by
  let d := coverData p v ε
  let z := d.z w
  have hη := hv.eta_pos
  have hz : ∀ x : ℝ, z-(x:ℂ) ≠ 0 := by
    intro x he
    have hh := congrArg Complex.im he
    have hp := CoverAux.projection_mem_upper v.xi hη hw
    change 0 < z.im at hp
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hh
    exact hp.ne' hh
  have hA : (Real.sqrt v.A:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hv.A_pos)
  have ht := CoverAux.tipRoot_ne_zero hη hw hi
  have hy : d.y w ≠ 0 := by
    rw [y_formula]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA (Complex.ofReal_ne_zero.mpr hε)) (hz v.s)) ht
  have hd := cover_phase_deriv d had hΘ hexp hw hy
  have hnum := congrArg (fun p : Polynomial ℝ => CoverAux.eval p z) (signed_logarithmic_numerator_polynomial p v hv hRight ε)
  simp only [CoverAux.eval_sub,CoverAux.eval_mul,CoverAux.eval_C,CoverAux.eval_X,CoverAux.eval_pow,
    CoverAux.eval_add,Complex.ofReal_ofNat] at hnum
  have heval2 : CoverAux.eval (2 : Polynomial ℝ) z = 2 := by simp [CoverAux.eval]
  rw [heval2] at hnum
  change deriv Θ w = _ at hd
  rw [coverData_E] at hd
  change deriv Θ w = CoverAux.zPrime v.eta w *
    (2*CoverAux.eval (energy p) z*CoverAux.eval ((Polynomial.C ε*numerator p v.v)).derivative z-
      CoverAux.eval ((Polynomial.C ε*numerator p v.v)) z*CoverAux.eval (energy p).derivative z)/
      (2*d.y w*CoverAux.eval (energy p) z) at hd
  simp only [CoverAux.eval_mul,CoverAux.eval_C] at hd
  rw [hnum,y_formula] at hd
  have htip : CoverAux.tipRoot v.eta w = w*CoverAux.zPrime v.eta w := by
    unfold CoverAux.tipRoot CoverAux.zPrime
    field_simp [CoverAux.upper_ne_zero hw]
    <;> ring
  rw [htip] at hd
  have hE : CoverAux.eval (energy p) z = z^4*(z+(p.g:ℝ))^2*(z-1)*(z-(p.e:ℝ)) := by
    simp [CoverAux.eval,energy]
    ring
  rw [hE] at hd
  rw [hd]
  simp only [phaseDifferential,Parameters.charges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero, log_ratio_derivative_rational v.xi v.eta _ hη hw]
  simp only [residuePolynomial,CoverAux.eval_add,CoverAux.eval_mul,CoverAux.eval_C,CoverAux.eval_sub,
    CoverAux.eval_X,show CoverAux.eval (1 : Polynomial ℝ) z = 1 from by simp [CoverAux.eval]]
  rw [show CoverAux.projection v.xi v.eta w = z from rfl]
  have hg : z+(p.g:ℝ) ≠ 0 := by simpa using hz (-(p.g:ℝ))
  have h0 : z ≠ 0 := by simpa using hz 0
  have h1 : z-1 ≠ 0 := by simpa using hz 1
  have he := hz (p.e:ℝ)
  change _ = _
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_zero,sub_neg_eq_add,sub_zero,show CoverAux.eval (1 : Polynomial ℝ) z = 1 from by simp [CoverAux.eval],
    show (coverData p v ε).z w = z from rfl]
  change _ = _
  field_simp [hA, Complex.ofReal_ne_zero.mpr hε, hz v.s, CoverAux.upper_ne_zero hw, CoverAux.zPrime_ne_zero hη hw hi,
    h0,hg,h1,he]
  <;> ring

#print axioms cover_deriv_off_tip
end ClosedProbe
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace







