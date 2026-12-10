module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.KernelLink
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing
 theorem packNat_getD (b : ℕ) (hb : 0<b) (xs : List ℕ) (hx : ∀x∈xs,x<b) (j : ℕ) :
    (packNat b xs/b^j)%b=xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp [packNat]
  | cons a xs ih =>
    have ha := hx a (by simp)
    have ht : ∀x∈xs,x<b := fun x h=>hx x (by simp [h])
    cases j with
    | zero => simp only [pow_zero,Nat.div_one,packNat,List.getD_cons_zero]; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    | succ j =>
      simp only [packNat,List.getD_cons_succ]
      rw [pow_succ,Nat.mul_comm (b^j) b,←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ha,zero_add]
      exact ih ht j
 theorem digits_ofFn (w d x : ℕ) (hx : x<2^(w*2^d)) :
    digits w d x=List.ofFn (fun i:Fin (2^d)=>(x >>> (w*i.val))%2^w) := by
  apply List.ext_getElem (by simp [digits_length])
  intro j hj1 hj2
  have he := packNat_getD (2^w) (by positivity) (digits w d x) (digits_bounded w d x hx) j
  rw [digits_pack] at he
  have hg : (digits w d x).getD j 0=(digits w d x)[j] := by
    simp [List.getD_eq_getElem?_getD,hj1]
  rw [hg] at he
  simpa only [List.getElem_ofFn,Nat.shiftRight_eq_div_pow,pow_mul] using he.symm
 theorem offsetDigits_length (w n x : ℕ) : (offsetDigits w n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [offsetDigits,List.length_cons,ih]
 theorem offsetDigits_getD (w n x j : ℕ) (hj : j<n) :
    (offsetDigits w n x).getD j 0=(((x/(2^w)^j)%2^w:ℕ):ℤ)-((2^(w-1):ℕ):ℤ) := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [offsetDigits]
    | succ j =>
      have hj' : j<n := by omega
      simpa only [offsetDigits,List.getD_cons_succ,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm] using ih (x/2^w) j hj'
 theorem offsetDigits_ofFn (w n x : ℕ) :
    offsetDigits w n x=List.ofFn (fun i:Fin n=>(((x/(2^w)^i.val)%2^w:ℕ):ℤ)-((2^(w-1):ℕ):ℤ)) := by
  apply List.ext_getElem (by simp [offsetDigits_length])
  intro j hj1 hj2
  have hj : j<n := by simpa only [offsetDigits_length] using hj1
  have he := offsetDigits_getD w n x j hj
  have hg : (offsetDigits w n x).getD j 0=(offsetDigits w n x)[j] := by
    simp [List.getD_eq_getElem?_getD,hj1]
  rw [hg] at he
  simpa only [List.getElem_ofFn] using he
 theorem signedDigits_offsetDigits (w d x : ℕ) (hx : x<2^(w*2^d)) :
    signedDigits w d x=offsetDigits w (2^d) x := by
  simp only [signedDigits,digits_ofFn w d x hx,List.map_ofFn,offsetDigits_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Nat.shiftRight_eq_div_pow,pow_mul,Function.comp_def]
#print axioms packNat_getD
#print axioms digits_ofFn
#print axioms offsetDigits_getD
#print axioms signedDigits_offsetDigits
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
