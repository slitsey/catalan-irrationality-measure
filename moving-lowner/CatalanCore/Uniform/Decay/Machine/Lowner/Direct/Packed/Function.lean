module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Meaning
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial Complex
 theorem zip_ofFn {n : ℕ} {α β : Type*} (f : Fin n→α) (g : Fin n→β) :
    (List.ofFn f).zip (List.ofFn g)=List.ofFn (fun i=>(f i,g i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp
 def kernelVector (p : Kernel.Poly) (i : Fin (2*p.pole+1)) : ℤ×ℤ :=
  ((((p.packed.1/(2^p.width)^i.val)%2^p.width:ℕ):ℤ)-((2^(p.width-1):ℕ):ℤ),
   (((p.packed.2/(2^p.width)^i.val)%2^p.width:ℕ):ℤ)-((2^(p.width-1):ℕ):ℤ))
 theorem kernelVector_list (p : Kernel.Poly) (hc : p.valid=true) :
    (offsetDigits p.width p.count p.packed.1).zip (offsetDigits p.width p.count p.packed.2)=List.ofFn (kernelVector p) := by
  rw [(polyFacts_of_valid p hc).count_eq,offsetDigits_ofFn,offsetDigits_ofFn,zip_ofFn]
  rfl
 theorem kernelVector_symmetric (p : Kernel.Poly) (hc : p.valid=true) :
    ∀i,(kernelVector p) i.rev=(kernelVector p) i := by
  intro i
  have h := polyFacts_of_valid p hc
  have hi : i.val<p.count := by rw [h.count_eq]; exact i.isLt
  have hs := h.symmetry i.val hi
  simp only [digit,Nat.shiftRight_eq_div_pow,pow_mul] at hs
  have hr : i.rev.val=p.count-1-i.val := by rw [h.count_eq]; simp only [Fin.val_rev]; omega
  apply Prod.ext
  · change ((((p.packed.1/(2^p.width)^i.rev.val)%2^p.width:ℕ):ℤ)-((2^(p.width-1):ℕ):ℤ))=_
    rw [hr]
    exact congrArg (fun z:ℕ=>(z:ℤ)-((2^(p.width-1):ℕ):ℤ)) hs.1.symm
  · change ((((p.packed.2/(2^p.width)^i.rev.val)%2^p.width:ℕ):ℤ)-((2^(p.width-1):ℕ):ℤ))=_
    rw [hr]
    exact congrArg (fun z:ℕ=>(z:ℤ)-((2^(p.width-1):ℕ):ℤ)) hs.2.symm
 theorem polyValue_kernelLaurent (p : Kernel.Poly) (hc : p.valid=true) (u : ℂ) :
    polyValue p u=(symmetricLaurent p.pole p.bits (kernelVector p)).eval u := by
  have hI : GaussianInt.toComplex (⟨0,1⟩:GaussianInt)=I := by simp [GaussianInt.toComplex_def']
  simp only [symmetricLaurent,Laurent.eval,coefficientCircuit_value]
  rw [←kernelVector_list p hc,foldr_zip_complex _ _ (by simp only [offsetDigits_length])]
  simp only [polyValue,kernelPolynomial,eval₂_add,eval₂_mul,eval₂_C,hI,scalarPolynomial_complex]
 noncomputable def kernelFunction (p : Kernel.Poly) (a h : ℚ) : ℝ→ℂ :=
  coefficientCurve p.pole p.bits (kernelVector p) a h
 theorem kernelFunction_continuous (p : Kernel.Poly) (a h : ℚ) : Continuous (kernelFunction p a h) :=
  coefficientCurve_continuous p.pole p.bits (kernelVector p) a h
 theorem kernelFunction_coordinate (p : Kernel.Poly) (hc : p.valid=true) (a h : ℚ) (hh : h≠0)
    (t : ℝ) (u : ℂ) (hu : ‖u‖=1) (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    polyValue p u=kernelFunction p a h t := by
  rw [polyValue_kernelLaurent p hc u]
  exact coefficientCurve_coordinate p.pole p.bits (kernelVector p) (decide_eq_true (kernelVector_symmetric p hc)) a h hh t u hu he
#print axioms kernelVector_symmetric
#print axioms polyValue_kernelLaurent
#print axioms kernelFunction_continuous
#print axioms kernelFunction_coordinate
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
