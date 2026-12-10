module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Algebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Decode
public import Mathlib.Data.Nat.Log
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Polynomial Fast.Packing
set_option maxHeartbeats 1000000
set_option Elab.async false

noncomputable def alignedPolynomial (p : Kernel.Poly) (bits pole : ℕ) : Polynomial GaussianInt :=
  monomial (pole-p.pole) ((2^(bits-p.bits):ℕ):GaussianInt)*Packed.kernelPolynomial p

theorem alignedPolynomial_mass (p : Kernel.Poly) (hp : p.valid=true) (bits pole : ℕ) :
    polynomialMass (alignedPolynomial p bits pole) ≤ p.integerMass*2^(bits-p.bits) := by
  have hm : polynomialMass (monomial (pole-p.pole) ((2^(bits-p.bits):ℕ):GaussianInt))=2^(bits-p.bits) := by
    rw [polynomialMass_monomial]
    unfold gaussianMass
    rw [Zsqrtd.re_natCast,Zsqrtd.im_natCast]
    simp
  exact (polynomialMass_mul _ _).trans (by
    rw [hm]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (2^(bits-p.bits)) (Packed.kernelPolynomial_mass p hp))

theorem alignedPolynomial_degree (p : Kernel.Poly) (hp : p.valid=true) (bits pole : ℕ)
    (hPole : p.pole ≤ pole) : (alignedPolynomial p bits pole).natDegree ≤ 2*pole := by
  have h := Packed.polyFacts_of_valid p hp
  have hd := Packed.kernelPolynomial_degree p hp
  rw [h.count_eq] at hd
  have hm := natDegree_mul_le (p := monomial (pole-p.pole) ((2^(bits-p.bits):ℕ):GaussianInt))
    (q := Packed.kernelPolynomial p)
  have he := natDegree_monomial_le ((2^(bits-p.bits):ℕ):GaussianInt) (m := pole-p.pole)
  exact hm.trans ((Nat.add_le_add he hd).trans (by omega))

theorem align_encode (p : Kernel.Poly) (hp : p.valid=true) (w bits pole : ℕ) (hw : 0<w) :
    align p w bits pole=Packed.encode w (alignedPolynomial p bits pole) := by
  unfold align
  rw [Packed.kernelPolynomial_encode p hp w hw]
  have he : (monomial (pole-p.pole) ((2^(bits-p.bits):ℕ):GaussianInt)).eval ((2^w:ℕ):GaussianInt)=
      ((2^(bits-p.bits+w*(pole-p.pole)):ℕ):GaussianInt) := by
    simp only [eval_monomial,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_add,pow_mul]
  simp only [Packed.encode,alignedPolynomial,eval_mul,he,Zsqrtd.re_mul,Zsqrtd.im_mul,
    Zsqrtd.re_natCast,Zsqrtd.im_natCast,mul_zero,zero_mul,sub_zero,add_zero]
  apply Prod.ext <;> dsimp only <;> push_cast <;> ring

noncomputable def homogeneousPolynomial (p : KernelCache) (z d : Kernel.Poly) : Polynomial GaussianInt :=
  (polynomialHorner (alignedPolynomial z (max z.bits d.bits) (max z.pole d.pole))
    (alignedPolynomial d (max z.bits d.bits) (max z.pole d.pole)) p.coefficients).1

theorem polynomialHorner_degree (Z D : Polynomial GaussianInt) (L : ℕ)
    (hZ : Z.natDegree ≤ L) (hD : D.natDegree ≤ L) (cs : List ((ℤ×ℤ)×ℚ)) :
    (polynomialHorner Z D cs).1.natDegree ≤ (cs.length-1)*L := by
  induction cs with
  | nil => simp [polynomialHorner]
  | cons c cs ih =>
    by_cases he : cs=[]
    · subst cs
      simp [polynomialHorner]
    · have hn : 1≤cs.length := by cases cs <;> simp_all
      have hden : (polynomialHorner Z D cs).2.natDegree ≤ cs.length*L := by
        rw [polynomialHorner_denominator]
        exact (natDegree_pow_le (p := D) (n := cs.length)).trans (Nat.mul_le_mul_left _ hD)
      have hleft : (C (⟨c.1.1,c.1.2⟩:GaussianInt)*(polynomialHorner Z D cs).2).natDegree ≤ cs.length*L := by
        exact (natDegree_mul_le (p := C (⟨c.1.1,c.1.2⟩:GaussianInt)) (q := (polynomialHorner Z D cs).2)).trans (by simpa only [natDegree_C,zero_add] using hden)
      have hright : (Z*(polynomialHorner Z D cs).1).natDegree ≤ cs.length*L := by
        apply (natDegree_mul_le (p := Z) (q := (polynomialHorner Z D cs).1)).trans
        calc Z.natDegree+(polynomialHorner Z D cs).1.natDegree ≤ L+(cs.length-1)*L := Nat.add_le_add hZ ih
             _ = (1+(cs.length-1))*L := by ring
             _ = cs.length*L := by congr 1; omega
      simpa only [polynomialHorner,List.length_cons,Nat.add_sub_cancel] using
        (natDegree_add_le _ _).trans (max_le hleft hright)

theorem homogeneousPolynomial_mass (p : KernelCache) (z d : Kernel.Poly)
    (hz : z.valid=true) (hd : d.valid=true) :
    polynomialMass (homogeneousPolynomial p z d) ≤
      (massHorner (z.integerMass*2^(max z.bits d.bits-z.bits))
        (d.integerMass*2^(max z.bits d.bits-d.bits)) p.coefficients).1 :=
  (polynomialHorner_mass
    (alignedPolynomial z (max z.bits d.bits) (max z.pole d.pole))
    (alignedPolynomial d (max z.bits d.bits) (max z.pole d.pole)) _ _
    (alignedPolynomial_mass z hz (max z.bits d.bits) (max z.pole d.pole))
    (alignedPolynomial_mass d hd (max z.bits d.bits) (max z.pole d.pole)) p.coefficients).1

theorem homogeneousPolynomial_degree (p : KernelCache) (z d : Kernel.Poly)
    (hz : z.valid=true) (hd : d.valid=true) :
    (homogeneousPolynomial p z d).natDegree ≤ 2*((p.coefficients.length-1)*max z.pole d.pole) := by
  have he := polynomialHorner_degree
    (alignedPolynomial z (max z.bits d.bits) (max z.pole d.pole))
    (alignedPolynomial d (max z.bits d.bits) (max z.pole d.pole)) (2*max z.pole d.pole)
    (alignedPolynomial_degree z hz (max z.bits d.bits) (max z.pole d.pole) (le_max_left _ _))
    (alignedPolynomial_degree d hd (max z.bits d.bits) (max z.pole d.pole) (le_max_right _ _)) p.coefficients
  unfold homogeneousPolynomial
  calc _ ≤ (p.coefficients.length-1)*(2*max z.pole d.pole) := he
       _ = 2*((p.coefficients.length-1)*max z.pole d.pole) := by ring

theorem log2_width_cap (cap : ℕ) : cap < 2^((Nat.log2 cap+3)-1) := by
  by_cases hc : cap=0
  · subst cap; simp
  · exact (Nat.log2_lt hc).mp (by omega)

theorem homogeneous_bounds (p : KernelCache) (z d : Kernel.Poly)
    (hz : z.valid=true) (hd : d.valid=true) :
    0<(p.homogeneous z d).width ∧
    (homogeneousPolynomial p z d).natDegree < (p.homogeneous z d).count ∧
    (p.homogeneous z d).count < 2^(p.homogeneous z d).depth ∧
    polynomialMass (homogeneousPolynomial p z d) < 2^((p.homogeneous z d).width-1) := by
  have hm := homogeneousPolynomial_mass p z d hz hd
  have hdeg := homogeneousPolynomial_degree p z d hz hd
  refine ⟨by simp only [homogeneous]; omega,?_,?_,?_⟩
  · simpa only [homogeneous] using Nat.lt_succ_of_le hdeg
  · apply (Nat.log2_lt (by simp only [homogeneous]; omega)).mp
    simp only [homogeneous]
    omega
  · exact hm.trans_lt (log2_width_cap _)

#print axioms alignedPolynomial_mass
#print axioms alignedPolynomial_degree
#print axioms align_encode
#print axioms homogeneous_bounds
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
