module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Access
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing
 theorem digits_packNat (w d : ℕ) (xs : List ℕ) (hlen : xs.length=2^d) (hx : ∀x∈xs,x<2^w) :
    digits w d (packNat (2^w) xs)=xs := by
  have hp : packNat (2^w) xs<2^(w*2^d) := by
    simpa only [hlen,←pow_mul] using packNat_lt (2^w) (by positivity) xs hx
  rw [digits_ofFn w d _ hp]
  apply List.ext_getElem (by simpa using hlen.symm)
  intro j hj1 hj2
  have he := packNat_getD (2^w) (by positivity) xs hx j
  have hg : xs.getD j 0=xs[j] := by simp [List.getD_eq_getElem?_getD,hj2]
  rw [hg] at he
  simpa only [List.getElem_ofFn,Nat.shiftRight_eq_div_pow,pow_mul] using he
 theorem signedDigits_biased (w d : ℕ) (hw : 0<w) (cs : List ℤ) (hlen : cs.length=2^d)
    (hc : ∀c∈cs,|c|<((2^(w-1):ℕ):ℤ)) :
    signedDigits w d (packInt (2^w:ℕ) cs+(offset w d:ℕ)).toNat=cs := by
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
  rw [ho,←hbias,signedDigits,digits_packNat w d _ (by simpa using hlen) hdigits]
  simp only [List.map_map,Function.comp_def]
  calc cs.map (fun c=>((c+(q:ℤ)).toNat:ℤ)-(q:ℤ))=cs.map id := by
        apply List.map_congr_left
        intro c ht
        have he : 0≤c+(q:ℤ) := by have h:=hlo c ht; omega
        rw [Int.toNat_of_nonneg he]
        simp
       _ = cs := by simp
 theorem packInt_zeros (b : ℤ) (n : ℕ) : packInt b (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,packInt,ih]
 theorem packInt_append_zeros (b : ℤ) (cs : List ℤ) (n : ℕ) :
    packInt b (cs++List.replicate n 0)=packInt b cs := by
  induction cs with
  | nil => simp [packInt,packInt_zeros]
  | cons c cs ih => simp only [List.cons_append,packInt,ih]
#print axioms digits_packNat
#print axioms signedDigits_biased
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
