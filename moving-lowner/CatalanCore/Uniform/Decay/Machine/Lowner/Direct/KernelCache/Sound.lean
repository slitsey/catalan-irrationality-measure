module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Normalize
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Radius
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Payload
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.ArithmeticInterface
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Polynomial Fast.Packing Packed
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem homogeneousValue_cons (c : ℂ) (cs : List ℂ) (z d : ℂ) :
    homogeneousValue (c::cs) z d=c*d^cs.length+z*homogeneousValue cs z d := by
  simp only [homogeneousValue,List.zipIdx_cons',List.map_cons,List.sum_cons,
    List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,pow_zero,mul_one,List.map_map,
    Function.comp_def,Prod.map,id_eq]
  congr 1
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hj : x.2<cs.length := by simpa using List.snd_lt_of_mem_zipIdx hx
  have he : cs.length-(x.2+1)=cs.length-1-x.2 := by omega
  rw [he,pow_succ]
  ring

theorem polynomialHorner_eval (Z D : Polynomial GaussianInt) (cs : List ((ℤ×ℤ)×ℚ)) (u : ℂ) :
    (polynomialHorner Z D cs).1.eval₂ GaussianInt.toComplex u =
      homogeneousValue (cs.map (fun c=>GaussianInt.toComplex (⟨c.1.1,c.1.2⟩:GaussianInt)))
        (Z.eval₂ GaussianInt.toComplex u) (D.eval₂ GaussianInt.toComplex u) := by
  induction cs with
  | nil => simp [polynomialHorner,homogeneousValue]
  | cons c cs ih =>
    simp only [polynomialHorner,eval₂_add,eval₂_mul,eval₂_C,List.map_cons]
    rw [polynomialHorner_denominator,eval₂_pow,ih,homogeneousValue_cons,List.length_map]

theorem homogeneousValue_div (cs : List ℂ) (z d α β : ℂ) (hα : α≠0) (hβ : β≠0) :
    homogeneousValue (cs.map (fun c=>c/β)) (z/α) (d/α)=
      homogeneousValue cs z d/(β*α^(cs.length-1)) := by
  simp only [homogeneousValue,List.length_map,List.zipIdx_map,List.map_map,
    Function.comp_def,Prod.map,id_eq]
  conv_rhs => rw [div_eq_mul_inv,←List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hj : x.2≤cs.length-1 := by
    have ht : x.2<cs.length := by simpa using List.snd_lt_of_mem_zipIdx hx
    omega
  rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,mul_assoc β,
    ←pow_add,Nat.add_sub_of_le hj]
  exact div_eq_mul_inv _ _


theorem alignedPolynomial_value (p : Kernel.Poly) (bits pole : ℕ)
    (hb : p.bits≤bits) (hp : p.pole≤pole) (u : ℂ) (hu : u≠0) :
    (alignedPolynomial p bits pole).eval₂ GaussianInt.toComplex u /
      ((2:ℂ)^bits*u^pole)=Packed.polyValue p u := by
  have hbits : (2:ℂ)^bits=2^(bits-p.bits)*2^p.bits := by
    rw [←pow_add,Nat.sub_add_cancel hb]
  have hpole : u^pole=u^(pole-p.pole)*u^p.pole := by
    rw [←pow_add,Nat.sub_add_cancel hp]
  simp only [alignedPolynomial,eval₂_mul,eval₂_monomial,map_natCast,map_pow,map_ofNat,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [hbits,hpole,Packed.polyValue]
  field_simp [hu]
  <;> ring

theorem homogeneous_meaning (cache : KernelCache) (z d : Kernel.Poly)
    (hz : z.valid=true) (hd : d.valid=true) (u : ℂ) (hu : u≠0) :
    Packed.polyValue (cache.homogeneous z d) u =
      homogeneousValue cache.centreCoefficients (Packed.polyValue z u) (Packed.polyValue d u) := by
  let bits := max z.bits d.bits
  let pole := max z.pole d.pole
  let Z := (alignedPolynomial z bits pole).eval₂ GaussianInt.toComplex u
  let D := (alignedPolynomial d bits pole).eval₂ GaussianInt.toComplex u
  let α := (2:ℂ)^bits*u^pole
  let β := (2:ℂ)^cache.bits
  have hα : α≠0 := by
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hu)
  have hβ : β≠0 := pow_ne_zero _ (by norm_num)
  have hZ : Z/α=Packed.polyValue z u := alignedPolynomial_value z bits pole
    (le_max_left _ _) (le_max_left _ _) u hu
  have hD : D/α=Packed.polyValue d u := alignedPolynomial_value d bits pole
    (le_max_right _ _) (le_max_right _ _) u hu
  let cs := cache.coefficients.map (fun c=>GaussianInt.toComplex (⟨c.1.1,c.1.2⟩:GaussianInt))
  have hcs : cache.centreCoefficients=cs.map (fun c=>c/β) := by
    simp only [centreCoefficients,cs,List.map_map,Function.comp_def,β]
    apply List.map_congr_left
    intro c hc
    exact coefficientValue_eq cache.bits c
  rw [hcs,←hZ,←hD,homogeneousValue_div cs Z D α β hα hβ]
  unfold Packed.polyValue
  rw [homogeneous_kernelPolynomial cache z d hz hd]
  change (polynomialHorner _ _ cache.coefficients).1.eval₂ GaussianInt.toComplex u /
    (2:ℂ)^(cache.bits+(cache.coefficients.length-1)*bits) /
    u^((cache.coefficients.length-1)*pole) = _
  rw [polynomialHorner_eval,div_div]
  congr 1
  simp only [cs,List.length_map,α,β,mul_pow,←pow_mul,pow_add]
  ring_nf

theorem homogeneousArithmeticSound : HomogeneousArithmeticSound := by
  intro cache cs z d hz hd hc u Z D hu hZ hD
  have hune : u≠0 := by intro he; simp [he] at hu
  rw [homogeneous_meaning cache z d hz hd u hune]
  exact radius_pointwise cache cs z d hz hd hc u Z D hu hZ hD

#print axioms homogeneousArithmeticSound
#print axioms homogeneousValue_cons
#print axioms polynomialHorner_eval
#print axioms homogeneousValue_div
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
