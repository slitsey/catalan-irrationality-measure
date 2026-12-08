module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Kernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelSigns
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Load
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelPoint
open Fast.Packing Polynomial Lowner.Integrals
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

noncomputable def complexPair (z : ℤ×ℤ) : ℂ := (z.1 : ℂ)+(z.2 : ℂ)*Complex.I
private theorem complexPair_add (x y : ℤ×ℤ) : complexPair (Kernel.cadd x y)=complexPair x+complexPair y := by
  simp only [Kernel.cadd,complexPair,Int.cast_add]
  ring
private theorem I_pow_mod (k : ℕ) : Complex.I^k=Complex.I^(k%4) := by
  have h4 : Complex.I^4=1 := by norm_num [pow_succ,Complex.I_sq]
  calc
    _ = Complex.I^(k%4+4*(k/4)) := congrArg (fun n : ℕ => Complex.I^n) (Nat.mod_add_div k 4).symm
    _ = _ := by rw [pow_add,pow_mul,h4,one_pow,mul_one]

theorem rotate_complex (z : ℤ×ℤ) (k : ℕ) : complexPair (Kernel.rotate z k)=Complex.I^k*complexPair z := by
  rw [I_pow_mod k]
  have hk : k%4<4 := Nat.mod_lt _ (by decide)
  interval_cases he : k%4 <;> apply Complex.ext <;>
    simp [Kernel.rotate,he,complexPair,pow_succ,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im] <;> ring

private theorem scalar_append (xs ys : List ℤ) :
    Packed.scalarPolynomial (xs++ys)=Packed.scalarPolynomial xs+X^xs.length*Packed.scalarPolynomial ys := by
  induction xs with
  | nil => simp [Packed.scalarPolynomial]
  | cons x xs ih => simp only [List.cons_append,Packed.scalarPolynomial,ih,List.length_cons,pow_succ]; ring

theorem load_split (w d re im : ℕ) :
    Packed.loadPolynomial w (d+1) (re,im)=
      Packed.loadPolynomial w d (re%2^(w*2^d),im%2^(w*2^d))+
        X^(2^d)*Packed.loadPolynomial w d (re >>> (w*2^d),im >>> (w*2^d)) := by
  simp only [Packed.loadPolynomial,Packed.signedDigits,Packed.digits,List.map_append,scalar_append,List.length_map,Packed.digits_length]
  ring

theorem pointRaw_eval (w d re im : ℕ) :
    complexPair (Kernel.pointRaw w d re im)=
      (Packed.loadPolynomial w d (re,im)).eval₂ GaussianInt.toComplex Complex.I := by
  induction d generalizing re im with
  | zero =>
    have htwo : GaussianInt.toComplex (2 : GaussianInt)=(2 : ℂ) := by norm_num [GaussianInt.toComplex_def]
    simp [Kernel.pointRaw,complexPair,Packed.loadPolynomial,Packed.signedDigits,Packed.digits,
      Packed.scalarPolynomial,GaussianInt.toComplex_def']
    <;> simp [eval₂_pow,eval₂_C,htwo] <;> ring
  | succ d ih =>
    rw [Kernel.pointRaw,complexPair_add,rotate_complex,ih,ih,load_split]
    simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X]

private theorem inverse_rotate (k : ℕ) : Complex.I^((4-k%4)%4)=(Complex.I^k)⁻¹ := by
  rw [I_pow_mod k]
  have hk : k%4<4 := Nat.mod_lt _ (by decide)
  interval_cases he : k%4 <;> norm_num [he,pow_succ,Complex.I_sq,Complex.inv_I]

noncomputable def meaning (p : Kernel.Poly) (u : ℂ) : ℂ :=
  (Packed.loadPolynomial p.width p.depth p.packed).eval₂ GaussianInt.toComplex u/(2^p.bits : ℂ)/u^p.pole

theorem point_eval (p : Kernel.Poly) : Coefficients.normalizer p.point=meaning p Complex.I := by
  have he : Coefficients.normalizer p.point=
      complexPair (Kernel.rotate (Kernel.pointRaw p.width p.depth p.packed.1 p.packed.2) ((4-p.pole%4)%4))/(2^p.bits : ℂ) := by
    simp only [Kernel.Poly.point,Coefficients.normalizer,complexPair,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
    ring
  rw [he,rotate_complex,pointRaw_eval,inverse_rotate]
  unfold meaning
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

#print axioms pointRaw_eval
#print axioms point_eval
end CatalanCore.Uniform.Decay.Machine.Direct.KernelPoint

