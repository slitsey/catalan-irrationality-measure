module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ReflectionGauge
@[expose] public section
set_option autoImplicit false
open Matrix Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def entryConjugateRingHom : Mat →+* Mat where
  toFun := entryConjugate
  map_one' := entryConjugate_one
  map_mul' := entryConjugate_mul
  map_zero' := by ext r a; simp [entryConjugate]
  map_add' := by intro A B; ext r a; simp [entryConjugate]

theorem entryConjugate_add (A B : Mat) : entryConjugate (A+B) = entryConjugate A+entryConjugate B :=
  entryConjugateRingHom.map_add A B

theorem entryConjugate_single (a b : Fin 4) (v : ℂ) :
    entryConjugate (single a b v : Mat) = single a b (star v) := by
  ext r s
  by_cases h : a = r <;> by_cases h' : b = s <;> simp [entryConjugate,Matrix.single_apply,h,h',Complex.star_def]

theorem entryConjugate_isUnit (A : Mat) (hA : IsUnit A) : IsUnit (entryConjugate A) :=
  hA.map entryConjugateRingHom

theorem reflectionSign_inv : (reflectionSign)⁻¹ = reflectionSign :=
  Matrix.inv_eq_right_inv reflectionSign_mul

theorem reflectionSign_product (A B : Mat) :
    reflectionSign*(A*B)*reflectionSign = (reflectionSign*A*reflectionSign)*(reflectionSign*B*reflectionSign) := by
  symm
  calc
    _ = reflectionSign*A*(reflectionSign*reflectionSign)*B*reflectionSign := by noncomm_ring
    _ = _ := by rw [reflectionSign_mul]; simp [Matrix.mul_assoc]

theorem reflectionSign_elementary (a b : Fin 4) (v : ℂ) :
    reflectionSign*(1+single a b v)*reflectionSign = 1+single a b
      ((![1,1,1,-1] : Fin 4 → ℂ) a*v*((![1,1,1,-1] : Fin 4 → ℂ) b)⁻¹) := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,reflectionSign_mul]
  congr 1
  have hd : ∀ a : Fin 4, (![1,1,1,-1] : Fin 4 → ℂ) a ≠ 0 := by intro a; fin_cases a <;> norm_num
  have hh := Seams.sandwich_single (![1,1,1,-1] : Fin 4 → ℂ) (![1,1,1,-1] : Fin 4 → ℂ) hd a b v
  change reflectionSign*single a b v*reflectionSign⁻¹ = _ at hh
  rw [reflectionSign_inv] at hh
  exact hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
