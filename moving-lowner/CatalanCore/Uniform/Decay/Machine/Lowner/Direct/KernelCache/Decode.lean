module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Polynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Decode
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Polynomial Fast.Packing Packed

theorem scalarPolynomial_coeff (cs : List ℤ) (i : ℕ) :
    (scalarPolynomial cs).coeff i=(cs.getD i 0:GaussianInt) := by
  induction cs generalizing i with
  | nil => simp [scalarPolynomial]
  | cons c cs ih =>
    cases i with
    | zero => simp [scalarPolynomial]
    | succ i =>
      rw [scalarPolynomial,coeff_add,coeff_C_succ,zero_add]
      simpa only [coeff_X_mul,List.getD_cons_succ] using ih i

theorem coefficientList_polynomial (P : Polynomial GaussianInt) (n : ℕ)
    (hn : P.natDegree<n) :
    scalarPolynomial ((List.range n).map (fun i=>(P.coeff i).re))+
      C (⟨0,1⟩:GaussianInt)*scalarPolynomial ((List.range n).map (fun i=>(P.coeff i).im))=P := by
  apply Polynomial.ext
  intro i
  simp only [coeff_add,coeff_C_mul,scalarPolynomial_coeff]
  by_cases hi : i<n
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
      Option.map_some,Option.getD_some]
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
  · have hp : P.coeff i=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hnone : (List.range n)[i]?=none := List.getElem?_eq_none (by simpa only [List.length_range] using Nat.le_of_not_gt hi)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,hnone,Option.map_none,Option.getD_none,hp]
    simp


theorem offsetDigits_packNat (w : ℕ) (xs : List ℕ) (hx : ∀x∈xs,x<2^w) :
    offsetDigits w xs.length (packNat (2^w) xs)=xs.map (fun x : ℕ =>(x:ℤ)-((2^(w-1):ℕ):ℤ)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := hx a (by simp)
    have ht : ∀x∈xs,x<2^w := fun x h=>hx x (by simp [h])
    simp only [List.length_cons,offsetDigits,packNat,List.map_cons]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,zero_add,ih ht]

theorem offsetDigits_prefix (w n m x : ℕ) (hn : n≤m) :
    offsetDigits w n x=(offsetDigits w m x).take n := by
  rw [show m=n+(m-n) by omega,offsetDigits_append]
  simp [List.take_append,offsetDigits_length]

 theorem offsetDigits_biased (w d : ℕ) (hw : 0<w) (cs : List ℤ) (hlen : cs.length=2^d)
    (hc : ∀c∈cs,|c|<((2^(w-1):ℕ):ℤ)) :
    offsetDigits w (2^d) (packInt (2^w:ℕ) cs+(offset w d:ℕ)).toNat=cs := by
  let q : ℕ := 2^(w-1)
  have hlo : ∀c∈cs,-(q:ℤ)≤c := fun c ht=>(abs_lt.mp (hc c ht)).1.le
  have hbias := congrArg Int.toNat (pack_bias_cast (2^w) q cs hlo)
  simp only [Int.toNat_natCast] at hbias
  have ho : (offset w d:ℤ)=(q:ℤ)*(units (2^w) cs.length:ℕ) := by
    rw [offset_units w d hw,hlen]
    dsimp [q]
    push_cast
    ring
  have hpow : 2^w=2*q := by
    dsimp [q]
    conv_lhs => rw [←Nat.sub_add_cancel (show 1≤w by omega),pow_succ]
    ring
  have hdigits : ∀x∈cs.map (fun c=>(c+(q:ℤ)).toNat),x<2^w := by
    intro x hx
    obtain ⟨c,ht,rfl⟩ := List.mem_map.mp hx
    have hh := abs_lt.mp (hc c ht)
    have he := Int.toNat_of_nonneg (by have h:=hlo c ht; omega : 0≤c+(q:ℤ))
    have hpow' : ((2^w:ℕ):ℤ)=2*(q:ℤ) := by exact_mod_cast hpow
    omega
  rw [ho,←hbias]
  have hdecode := offsetDigits_packNat w _ hdigits
  simp only [List.length_map,hlen] at hdecode
  rw [hdecode]
  simp only [List.map_map,Function.comp_def]
  calc cs.map (fun c=>((c+(q:ℤ)).toNat:ℤ)-(q:ℤ))=cs.map id := by
        apply List.map_congr_left
        intro c ht
        have he : 0≤c+(q:ℤ) := by have h:=hlo c ht; omega
        rw [Int.toNat_of_nonneg he]
        simp
       _ = cs := by simp

theorem loadPolynomial_encode (w d : ℕ) (hw : 0<w) (P : Polynomial GaussianInt)
    (hd : P.natDegree<2^d) (hm : polynomialMass P<2^(w-1)) :
    loadPolynomial w d (((encode w P).1+(offset w d:ℕ)).toNat,
      ((encode w P).2+(offset w d:ℕ)).toNat)=P := by
  let re := (List.range (2^d)).map (fun i=>(P.coeff i).re)
  let im := (List.range (2^d)).map (fun i=>(P.coeff i).im)
  have hr : ∀c∈re,|c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact (coefficient_guard_of_mass (w-1) P hm i).1
  have hi : ∀c∈im,|c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact (coefficient_guard_of_mass (w-1) P hm i).2
  simp only [encode,loadPolynomial]
  rw [packed_real P (2^w) (2^d) hd,packed_imag P (2^w) (2^d) hd]
  rw [signedDigits_biased w d hw re (by simp [re]) hr,
    signedDigits_biased w d hw im (by simp [im]) hi]
  exact coefficientList_polynomial P (2^d) hd

#print axioms loadPolynomial_encode
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
