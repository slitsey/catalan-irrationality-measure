module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.AnchorCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeOperations
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Meaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open Arithmetic

theorem alternatingSum_eval (cs : List ℤ) :
    cs.foldr (fun (c : ℤ) (r : ℂ) => (c : ℂ)+(-1)*r) 0 = (alternatingSum cs : ℂ) := by
  induction cs with
  | nil => simp [alternatingSum]
  | cons c cs ih =>
    simp only [List.foldr_cons,alternatingSum,ih,Int.cast_sub]
    ring

theorem seedTime_zero_im (scale : ℕ) (p : Kernel.Poly) (hp : p.valid=true)
    (hb : p.bits=0) (ho : p.pole%2=1) :
    (seedTime scale p 0).im = (anchorNumerator p : ℝ)/(2*scale) := by
  have h := seed_compatible scale p hp 0 (by constructor <;> norm_num) (-1) (by norm_num) (by norm_num)
  rw [← h]
  have hI : GaussianInt.toComplex (⟨0,1⟩ : GaussianInt)=Complex.I := by
    simp [GaussianInt.toComplex_def']
  simp only [seedCircle,Packed.polyValue,Packed.kernelPolynomial,eval₂_add,eval₂_mul,eval₂_C,
    hI,Packed.scalarPolynomial_complex,alternatingSum_eval,hb,pow_zero,div_one,
    (Nat.odd_iff.mpr ho).neg_one_pow]
  have hd : 2*(scale : ℂ) = ((2*(scale : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hd,Complex.div_ofReal_im]
  simp [anchorNumerator,Complex.div_im,Complex.mul_im]

theorem anchorCheck_sound (scale : ℕ) (p : Kernel.Poly) (positive : Bool) (num den : ℕ)
    (hp : p.valid=true) (hcheck : anchorCheck scale p positive num den=true) :
    (num : ℝ)/den ≤ if positive then (seedTime scale p 0).im else -(seedTime scale p 0).im := by
  have h := of_decide_eq_true hcheck
  obtain ⟨hb,ho,hs,hd,hh⟩ := h
  rw [seedTime_zero_im scale p hp hb ho]
  have hsR : (0 : ℝ)<scale := by exact_mod_cast hs
  have hdR : (0 : ℝ)<den := by exact_mod_cast hd
  cases positive <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hh ⊢
  · have hr : (num : ℝ)*2*scale ≤ -(anchorNumerator p : ℝ)*den := by exact_mod_cast hh
    rw [← neg_div]
    apply (div_le_div_iff₀ hdR (by positivity : (0 : ℝ)<2*scale)).mpr
    nlinarith
  · have hr : (num : ℝ)*2*scale ≤ (anchorNumerator p : ℝ)*den := by exact_mod_cast hh
    exact (div_le_div_iff₀ hdR (by positivity : (0 : ℝ)<2*scale)).mpr (by nlinarith [hr])
#print axioms anchorCheck_sound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
