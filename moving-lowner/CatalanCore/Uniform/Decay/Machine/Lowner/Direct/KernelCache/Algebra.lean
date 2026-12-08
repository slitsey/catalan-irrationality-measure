module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Runtime
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Polynomial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Polynomial Fast.Packing

noncomputable def polynomialHorner (Z D : Polynomial GaussianInt) :
    List ((ℤ×ℤ)×ℚ) → Polynomial GaussianInt × Polynomial GaussianInt
  | [] => (0,1)
  | c::cs =>
    let tail := polynomialHorner Z D cs
    (C (⟨c.1.1,c.1.2⟩:GaussianInt)*tail.2+Z*tail.1,D*tail.2)

theorem horner_encode (w : ℕ) (Z D : Polynomial GaussianInt) (cs : List ((ℤ×ℤ)×ℚ)) :
    horner (Packed.encode w Z) (Packed.encode w D) cs =
      (Packed.encode w (polynomialHorner Z D cs).1,
       Packed.encode w (polynomialHorner Z D cs).2) := by
  induction cs with
  | nil => simp [horner,polynomialHorner,Packed.encode]
  | cons c cs ih =>
    simp only [horner,polynomialHorner,ih]
    simp only [Packed.encode,Kernel.cmul,Kernel.cadd,eval_add,eval_mul,eval_C,
      Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
    apply Prod.ext <;> apply Prod.ext <;> simp <;> ring

theorem polynomialHorner_denominator (Z D : Polynomial GaussianInt) (cs : List ((ℤ×ℤ)×ℚ)) :
    (polynomialHorner Z D cs).2=D^cs.length := by
  induction cs with
  | nil => simp [polynomialHorner]
  | cons c cs ih => simpa only [polynomialHorner,List.length_cons,ih] using (pow_succ' D cs.length).symm

theorem polynomialHorner_mass (Z D : Polynomial GaussianInt) (mz md : ℕ)
    (hZ : polynomialMass Z≤mz) (hD : polynomialMass D≤md) (cs : List ((ℤ×ℤ)×ℚ)) :
    polynomialMass (polynomialHorner Z D cs).1≤(massHorner mz md cs).1 ∧
    polynomialMass (polynomialHorner Z D cs).2≤(massHorner mz md cs).2 := by
  induction cs with
  | nil =>
    have h1 : polynomialMass (1:Polynomial GaussianInt)=1 := by
      simpa [gaussianMass] using Packed.polynomialMass_C (1:GaussianInt)
    constructor
    · simp [polynomialHorner,massHorner,polynomialMass]
    · simpa only [polynomialHorner,massHorner] using h1.le
  | cons c cs ih =>
    have hc : polynomialMass (C (⟨c.1.1,c.1.2⟩:GaussianInt))=centreMass c.1 := by
      simpa [centreMass,gaussianMass] using Packed.polynomialMass_C (⟨c.1.1,c.1.2⟩:GaussianInt)
    constructor
    · exact (polynomialMass_add _ _).trans (Nat.add_le_add
        ((polynomialMass_mul _ _).trans (by rw [hc]; exact Nat.mul_le_mul_left _ ih.2))
        ((polynomialMass_mul _ _).trans (Nat.mul_le_mul hZ ih.1)))
    · exact (polynomialMass_mul _ _).trans (Nat.mul_le_mul hD ih.2)

#print axioms polynomialHorner_mass
#print axioms horner_encode
#print axioms polynomialHorner_denominator
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
