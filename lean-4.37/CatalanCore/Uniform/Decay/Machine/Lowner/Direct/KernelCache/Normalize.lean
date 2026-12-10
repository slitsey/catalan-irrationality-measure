module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Decode
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Polynomial Fast.Packing Packed
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem coefficientDigits_encode (w d n : ℕ) (hw : 0<w) (P : Polynomial GaussianInt)
    (hd : P.natDegree<2^d) (hn : n≤2^d) (hm : polynomialMass P<2^(w-1)) :
    offsetDigits w n ((encode w P).1+(offset w d:ℕ)).toNat =
      (List.range n).map (fun i=>(P.coeff i).re) ∧
    offsetDigits w n ((encode w P).2+(offset w d:ℕ)).toNat =
      (List.range n).map (fun i=>(P.coeff i).im) := by
  have hr : ∀c∈(List.range (2^d)).map (fun i=>(P.coeff i).re),
      |c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact (coefficient_guard_of_mass (w-1) P hm i).1
  have hi : ∀c∈(List.range (2^d)).map (fun i=>(P.coeff i).im),
      |c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact (coefficient_guard_of_mass (w-1) P hm i).2
  simp only [encode]
  rw [packed_real P (2^w) (2^d) hd,packed_imag P (2^w) (2^d) hd]
  rw [offsetDigits_prefix w n (2^d) _ hn,offsetDigits_prefix w n (2^d) _ hn]
  rw [offsetDigits_biased w d hw _ (by simp) hr,
      offsetDigits_biased w d hw _ (by simp) hi]
  simp only [←List.map_take,List.take_range,Nat.min_eq_left hn]
  trivial

theorem homogeneous_packed (p : KernelCache) (z d : Kernel.Poly)
    (hz : z.valid=true) (hd : d.valid=true) :
    (p.homogeneous z d).packed =
    (((encode (p.homogeneous z d).width (homogeneousPolynomial p z d)).1+
        (offset (p.homogeneous z d).width (p.homogeneous z d).depth:ℕ)).toNat,
     ((encode (p.homogeneous z d).width (homogeneousPolynomial p z d)).2+
        (offset (p.homogeneous z d).width (p.homogeneous z d).depth:ℕ)).toNat) := by
  have hw := (homogeneous_bounds p z d hz hd).1
  dsimp only [homogeneous] at hw ⊢
  simp only [offset_kernel]
  rw [align_encode z hz _ _ _ hw,align_encode d hd _ _ _ hw,horner_encode]
  rfl

theorem homogeneous_kernelPolynomial (p : KernelCache) (z d : Kernel.Poly)
    (hz : z.valid=true) (hd : d.valid=true) :
    Packed.kernelPolynomial (p.homogeneous z d)=homogeneousPolynomial p z d := by
  obtain ⟨hw,hdeg,hn,hm⟩ := homogeneous_bounds p z d hz hd
  have he := coefficientDigits_encode _ _ _ hw (homogeneousPolynomial p z d)
    (hdeg.trans hn) hn.le hm
  rw [Packed.kernelPolynomial,homogeneous_packed p z d hz hd,he.1,he.2]
  exact coefficientList_polynomial _ _ hdeg

#print axioms homogeneous_kernelPolynomial
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
