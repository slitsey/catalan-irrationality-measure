module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceFunctions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.WeightedSound
public import Mathlib.Algebra.Ring.Int.Parity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Symmetric
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
open Polynomial Fast.Packing Set MeasureTheory

theorem gFunction_integral (p : Kernel.Piece) (hc : Checked p) :
    (∫t in (p.a:ℝ)..((p.a+p.h:ℚ):ℝ),gFunction p t)=
      Packed.polynomialIntegral (Packed.kernelListPolynomial (kvFactors p)) (2^p.integralDepth)
        (kvTotal p) (kvPole p) p.h := by
  apply Packed.integral_of_coordinate_polynomial _ _ _ _
    ((Packed.kernelList_degree _ hc.kv_valid).trans_lt hc.kv_degree) p.a p.h hc.positive_h
  intro t ht u hu he
  dsimp only [kvTotal,kvPole]
  rw [Packed.kernelList_value _ u (by intro hz; simpa [hz] using hu)]
  exact list_coordinate _ hc.kv_valid _ _ hc.positive_h.ne' t u hu he



theorem signed_weight (k : ℤ) (h : ℝ) :
    h/2*((1+(-1:ℝ)^k.natAbs)/(1-(k.natAbs:ℝ)^2))=
      if k%2=0 then h/(1-(k:ℝ)^2) else 0 := by
  have hs : (k.natAbs:ℝ)^2=(k:ℝ)^2 := by
    have hi : (k.natAbs:ℤ)^2=k^2 := by rw [Int.natCast_natAbs]; exact sq_abs k
    have hr := congrArg (fun z : ℤ=>(z:ℝ)) hi
    simpa only [Int.cast_pow,Int.cast_natCast] using hr
  rw [hs,neg_one_pow_eq_ite]
  simp only [Int.natAbs_even]
  by_cases hk : k%2=0
  · have he : Even k := ⟨k/2,by omega⟩
    simp only [he,hk,if_true]
    ring
  · have he : ¬Even k := by rintro ⟨j,hj⟩; omega
    simp [he,hk]

theorem exactTerm_real (pole total index : ℕ) (c : ℤ) (h : ℚ) :
    (WeightedProof.exactTerm pole total h.num h.den index c:ℝ)=
      (c:ℝ)/(2^total:ℝ)*((h:ℝ)/2*((1+(-1:ℝ)^(((index:ℤ)-(pole:ℤ)).natAbs))/
        (1-((((index:ℤ)-(pole:ℤ)).natAbs):ℝ)^2))) := by
  rw [signed_weight]
  have hn : (h.num:ℝ)/(h.den:ℝ)=(h:ℝ) := by exact_mod_cast Rat.num_div_den h
  by_cases hk : ((index:ℤ)-(pole:ℤ))%2=0
  · simp only [WeightedProof.exactTerm,hk,ite_true]
    push_cast
    rw [←hn]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp only [WeightedProof.exactTerm,hk,ite_false,Rat.cast_zero,mul_zero]

theorem polynomialIntegral_components (P : Polynomial GaussianInt) (N total pole : ℕ) (h : ℚ) :
    (Packed.polynomialIntegral P N total pole h).re=
       ((∑j∈Finset.range N,WeightedProof.exactTerm pole total h.num h.den j (P.coeff j).re:ℚ):ℝ) ∧
    (Packed.polynomialIntegral P N total pole h).im=
       ((∑j∈Finset.range N,WeightedProof.exactTerm pole total h.num h.den j (P.coeff j).im:ℚ):ℝ) := by
  have hpow : (2^total:ℂ)=((2^total:ℝ):ℂ) := by norm_cast
  constructor
  · simp only [Packed.polynomialIntegral,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hpow,
      Complex.div_ofReal_re,←GaussianInt.intCast_re]
    simp_rw [←exactTerm_real]
    rw [Rat.cast_sum]
    apply Finset.sum_bij (fun (i:Fin N) _=>i.val)
    · intro i hi; exact Finset.mem_range.mpr i.isLt
    · intro i hi j hj he; exact Fin.ext he
    · intro j hj; exact ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_univ _,rfl⟩
    · intro i hi; rfl
  · simp only [Packed.polynomialIntegral,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,hpow,
      Complex.div_ofReal_im,←GaussianInt.intCast_im]
    simp_rw [←exactTerm_real]
    rw [Rat.cast_sum]
    apply Finset.sum_bij (fun (i:Fin N) _=>i.val)
    · intro i hi; exact Finset.mem_range.mpr i.isLt
    · intro i hi j hj he; exact Fin.ext he
    · intro j hj; exact ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_univ _,rfl⟩
    · intro i hi; rfl

theorem integral_rounding (p : Kernel.Piece) (hc : Checked p) (hw : 0<p.integralWidth) :
    let c := Packed.polynomialIntegral (Packed.kernelListPolynomial (kvFactors p)) (2^p.integralDepth) (kvTotal p) (kvPole p) p.h
    |((if p.imaginary then (rounded p).2 else (rounded p).1:ℤ):ℝ)/2^p.precision-
      (if p.imaginary then c.im else c.re)|≤(2^p.integralDepth:ℝ)/2^p.precision := by
  have hdeg := (Packed.kernelList_degree _ hc.kv_valid).trans_lt hc.kv_degree
  have hcap := (Packed.kernelList_mass _ hc.kv_valid).trans_lt hc.kv_cap
  have hb := WeightedProof.kernel_weighted_error (Packed.kernelListPolynomial (kvFactors p))
    p.integralWidth p.integralDepth (kvPole p) (kvTotal p) p.precision p.h.num p.h.den hw hc.precision_le p.h.den_pos hdeg hcap
  have he := polynomialIntegral_components (Packed.kernelListPolynomial (kvFactors p)) (2^p.integralDepth) (kvTotal p) (kvPole p) p.h
  rw [←Packed.kernelList_encode _ hc.kv_valid p.integralWidth hw] at hb
  cases hi : p.imaginary
  · simp only [hi,Bool.false_eq_true,if_false,he.1]
    have hr := (Rat.cast_le (K:=ℝ)).mpr hb.1
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast,rounded,kvPacked] using hr
  · simp only [hi,if_true,he.2]
    have hr := (Rat.cast_le (K:=ℝ)).mpr hb.2
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast,rounded,kvPacked] using hr

#print axioms integral_rounding
end CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
