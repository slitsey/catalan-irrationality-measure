module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceBounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PartitionSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralError
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
open Set MeasureTheory
open CatalanCore.Uniform.Decay.CurveSign
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem scalar_target {x c r s e b lo hi : ℝ} (hs : s=1 ∨ s= -1)
    (hx : |x-s*c|≤e) (hr : |r-c|≤b)
    (hl : lo≤s*r-(e+b)) (hh : s*r+(e+b)≤hi) : lo≤x ∧ x≤hi := by
  have hx' := abs_le.mp hx
  have hr' := abs_le.mp hr
  rcases hs with rfl | rfl <;> constructor <;> linarith

theorem piece_target (pc : PieceCertificate) (factors : RowFactorTriple) (I : IntegralData)
    (imaginary negate : Bool) (hI : I.Regular) (hf : FactorsEnclose pc.a pc.h factors I)
    (ha : 0≤pc.a) (hb : pc.a+pc.h≤1)
    (hc : (kernelPiece pc factors imaginary negate).check=true) :
    let p := kernelPiece pc factors imaginary negate
    (RatInterval.mk p.target.1 p.target.2).Contains
      (if imaginary then (∫t in (pc.a:ℝ)..((pc.a+pc.h:ℚ):ℝ),signedNumerator I negate t/(I.denominator t*I.radical t)).im
       else (∫t in (pc.a:ℝ)..((pc.a+pc.h:ℚ):ℝ),signedNumerator I negate t/(I.denominator t*I.radical t)).re) := by
  let p := kernelPiece pc factors imaginary negate
  have hp := checked p hc
  have hv : p.v.valid=true := by
    have hh := hp.valid
    simp only [List.all_cons,List.all_append,Bool.and_eq_true] at hh
    tauto
  let t0 : ℝ := ((pc.a+pc.h/2:ℚ):ℝ)
  have ht0 : t0∈Icc (pc.a:ℝ) ((pc.a+pc.h:ℚ):ℝ) := by
    have hh : 0<(pc.h:ℝ) := Rat.cast_pos.mpr hp.positive_h
    dsimp [t0]
    constructor <;> push_cast <;> linarith
  have he0 : (t0:ℂ)=(pc.a:ℂ)+(pc.h:ℂ)/2+(pc.h:ℂ)*(Complex.I+Complex.I⁻¹)/4 := by
    simp only [Complex.inv_I,add_neg_cancel,mul_zero,zero_div,add_zero]
    dsimp [t0]
    push_cast
    ring
  have hv0 : vFunction p t0=pc.v.eval Complex.I := by
    rw [vFunction,←Packed.kernelFunction_coordinate p.v hv p.a p.h hp.positive_h.ne' t0 Complex.I Complex.norm_I he0,
      Packed.polyValue_packedV p.v hv]
    rfl
  have hsign := KernelSigns.kernelPiece_pointSign pc factors I imaginary negate hf hc
  have hsign' : 0<(sigma p:ℝ)*(vFunction p t0*I.denominator t0*I.radical t0).re := by
    rw [hv0]
    cases hpos : pc.positive <;> simpa only [PointSign,hpos,if_true,Bool.false_eq_true,if_false,sigma,p,kernelPiece,
      Rat.cast_neg,Rat.cast_one,one_mul,neg_mul,neg_pos] using hsign
  have hsub : Icc (pc.a:ℝ) ((pc.a+pc.h:ℚ):ℝ)⊆Icc (0:ℝ) 1 := by
    intro t ht
    exact ⟨(Rat.cast_nonneg.mpr ha).trans ht.1,ht.2.trans (by simpa only [Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hb)⟩
  have hsigma : (sigma p:ℝ)=1 ∨ (sigma p:ℝ)= -1 := by
    cases hpos : p.positive <;> simp [sigma,hpos]
  have hK : ContinuousOn (signedNumerator I negate) (Icc (pc.a:ℝ) ((pc.a+pc.h:ℚ):ℝ)) := by
    cases negate
    · exact hI.numerator.mono hsub
    · exact (hI.numerator.mono hsub).neg
  have he := actual_estimates pc factors I imaginary negate hf hc
  let c := Packed.polynomialIntegral (Packed.kernelListPolynomial (kvFactors p)) (2^p.integralDepth) (kvTotal p) (kvPole p) p.h
  have hdlt : (pc.delta:ℝ)<1 := by exact_mod_cast (show pc.delta<1 from hp.delta_lt)
  have hm := piece_error_with_approximation
    (show (pc.a:ℝ)≤((pc.a+pc.h:ℚ):ℝ) from le_trans ht0.1 ht0.2)
    hsigma hdlt hK (hI.denominator.mono hsub) (hI.radical.mono hsub)
    (Packed.kernelFunction_continuous p.v p.a p.h).continuousOn
    (fun t ht=>hI.square t (hsub ht)) (fun t ht=>(he t ht).1)
    (fun t ht=>(he t ht).2.1) ht0 hsign'
    ((gFunction_continuous p).intervalIntegrable (pc.a:ℝ) ((pc.a+pc.h:ℚ):ℝ))
    (fun t ht=>(he t ht).2.2) (gFunction_integral p hp)
  have hw : 0<p.integralWidth := by dsimp [p,kernelPiece]; omega
  have hr := integral_rounding p hp hw
  have hm' :
      |(if imaginary then (∫t in (pc.a:ℝ)..((pc.a+pc.h:ℚ):ℝ),signedNumerator I negate t/(I.denominator t*I.radical t)).im
         else (∫t in (pc.a:ℝ)..((pc.a+pc.h:ℚ):ℝ),signedNumerator I negate t/(I.denominator t*I.radical t)).re)-
       (sigma p:ℝ)*(if imaginary then c.im else c.re)|≤
      (pc.h:ℝ)*((kvRadius p:ℝ)+((kvMass p+kvRadius p:ℚ):ℝ)*(pc.delta:ℝ)/(1-(pc.delta:ℝ))) := by
    have hd : ((pc.a+pc.h:ℚ):ℝ)-(pc.a:ℝ)=(pc.h:ℝ) := by push_cast; ring
    rw [hd] at hm
    cases imaginary
    · exact (by simpa only [c,Bool.false_eq_true,ite_false,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
        (Complex.abs_re_le_norm _).trans hm)
    · exact (by simpa only [c,ite_true,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using
        (Complex.abs_im_le_norm _).trans hm)
  apply scalar_target hsigma hm' hr
  · have hl : (p.target.1:ℝ)≤((centre p-error p:ℚ):ℝ) := by exact_mod_cast hp.target_lo
    have hph : p.h=pc.h := rfl
    have hpd : p.delta=pc.delta := rfl
    have hpt : p.target=(kernelPiece pc factors imaginary negate).target := rfl
    simpa only [centre,error,sigma,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_intCast,Rat.cast_natCast,Rat.cast_one,mul_div_assoc,hph,hpd,hpt] using hl
  · have hh : ((centre p+error p:ℚ):ℝ)≤(p.target.2:ℝ) := by exact_mod_cast hp.target_hi
    have hph : p.h=pc.h := rfl
    have hpd : p.delta=pc.delta := rfl
    have hpt : p.target=(kernelPiece pc factors imaginary negate).target := rfl
    simpa only [centre,error,sigma,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_intCast,Rat.cast_natCast,Rat.cast_one,mul_div_assoc,hph,hpd,hpt] using hh

#print axioms piece_target
end CatalanCore.Uniform.Decay.Machine.Direct.PieceProof

namespace CatalanCore.Uniform.Decay.Machine.Direct
open MeasureTheory

theorem packedPieceSound : PackedPieceSound := by
  intro n leaf pc factors I hI hf ha hb hc
  have hp := PieceProof.piece_target pc factors I (leafImaginary leaf) (leafNegate leaf) hI hf ha hb hc
  cases leaf <;>
    simpa only [kernelPiece,pieceTarget,leafImaginary,leafNegate,leafComponent,Component.value,
      PieceProof.signedNumerator,Bool.false_eq_true,ite_false,ite_true,neg_div,
      intervalIntegral.integral_neg,Complex.neg_re,IntegralData.integrand] using hp

theorem packedNumericSound : NumericSound packedNumericTest :=
  packedNumericSound_of_pieceSound packedPieceSound

#print axioms packedPieceSound
#print axioms packedNumericSound
end CatalanCore.Uniform.Decay.Machine.Direct
