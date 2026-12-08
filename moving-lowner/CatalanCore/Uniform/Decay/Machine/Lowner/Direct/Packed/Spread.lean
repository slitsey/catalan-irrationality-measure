module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Digits
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing
 def digits (w : ℕ) : ℕ→ℕ→List ℕ
  | 0,x => [x]
  | d+1,x => digits w d (x%2^(w*2^d))++digits w d (x >>> (w*2^d))
 theorem digits_length (w d x : ℕ) : (digits w d x).length=2^d := by
  induction d generalizing x with
  | zero => simp [digits]
  | succ d ih => simp only [digits,List.length_append,ih]; omega
 theorem digits_pack (w d x : ℕ) : packNat (2^w) (digits w d x)=x := by
  induction d generalizing x with
  | zero => simp [digits,packNat]
  | succ d ih =>
    simp only [digits,packNat_append,digits_length,ih,←pow_mul,Nat.shiftRight_eq_div_pow]
    exact Nat.mod_add_div _ _
 theorem digits_bounded (w d x : ℕ) (hx : x<2^(w*2^d)) : ∀n∈digits w d x,n<2^w := by
  induction d generalizing x with
  | zero => simpa [digits] using hx
  | succ d ih =>
    have htop : 2^(w*2^(d+1))=2^(w*2^d)*2^(w*2^d) := by
      rw [show w*2^(d+1)=w*2^d+w*2^d by rw [pow_succ]; ring,pow_add]
    have hlow : x%2^(w*2^d)<2^(w*2^d) := Nat.mod_lt _ (by positivity)
    have hhi : x >>> (w*2^d)<2^(w*2^d) := by
      rw [Nat.shiftRight_eq_div_pow]
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      simpa only [htop] using hx
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact ih _ hlow n hn
    · exact ih _ hhi n hn
 theorem spread_packNat (w0 w d : ℕ) (xs : List ℕ) (hlen : xs.length=2^d)
    (hx : ∀x∈xs,x<2^w0) : spread w0 w d (packNat (2^w0) xs)=packNat (2^w) xs := by
  induction d generalizing xs with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
    simp [spread,packNat]
  | succ d ih =>
    let lo := xs.take (2^d)
    let hi := xs.drop (2^d)
    have hpow : 2^(d+1)=2^d+2^d := by omega
    have hlo : lo.length=2^d := by simp [lo,List.length_take,hlen,hpow]
    have hhi : hi.length=2^d := by simp [hi,List.length_drop,hlen,hpow]
    have hxl : ∀x∈lo,x<2^w0 := fun x ht=>hx x (List.mem_of_mem_take ht)
    have hxh : ∀x∈hi,x<2^w0 := fun x ht=>hx x (List.mem_of_mem_drop ht)
    have hs : lo++hi=xs := List.take_append_drop _ _
    have hlb : packNat (2^w0) lo<2^(w0*2^d) := by
      simpa only [hlo,←pow_mul] using packNat_lt (2^w0) (by positivity) lo hxl
    have he : packNat (2^w0) xs=packNat (2^w0) lo+2^(w0*2^d)*packNat (2^w0) hi := by
      rw [←hs,packNat_append,hlo,←pow_mul]
    have hm : packNat (2^w0) xs%2^(w0*2^d)=packNat (2^w0) lo := by
      rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlb]
    have hd : packNat (2^w0) xs >>> (w0*2^d)=packNat (2^w0) hi := by
      rw [Nat.shiftRight_eq_div_pow,he,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlb,zero_add]
    rw [spread,hm,hd,ih lo hlo hxl,ih hi hhi hxh,Nat.shiftLeft_eq,←hs,packNat_append,hlo,←pow_mul]
    ring
 def signedDigits (w d x : ℕ) : List ℤ := (digits w d x).map (fun n : ℕ=>(n:ℤ)-(2^(w-1):ℕ))
 theorem signedDigits_length (w d x : ℕ) : (signedDigits w d x).length=2^d := by
  simp [signedDigits,digits_length]
 theorem packInt_sub_nat (b q : ℕ) (xs : List ℕ) :
    packInt b (xs.map (fun n : ℕ=>(n:ℤ)-(q:ℤ)))=(packNat b xs:ℤ)-(q:ℤ)*units b xs.length := by
  induction xs with
  | nil => simp [packInt,packNat,units]
  | cons x xs ih =>
    simp only [List.map_cons,packInt,packNat,List.length_cons,units,ih,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
 theorem unpack_signedDigits (w0 w d x : ℕ) (hw : 0<w) (hx : x<2^(w0*2^d)) :
    unpack w0 w d x=packInt (2^w:ℕ) (signedDigits w0 d x) := by
  have hs := spread_packNat w0 w d (digits w0 d x) (digits_length _ _ _) (digits_bounded _ _ _ hx)
  rw [digits_pack] at hs
  have hm : (2^(w*2^d)-1)/(2^w-1)=units (2^w) (2^d) := by
    simpa only [fastUnits,←pow_mul] using fastUnits_eq (2^w) (2^d) (one_lt_pow' (by decide) (Nat.ne_of_gt hw))
  simp only [unpack,hs,hm,signedDigits,packInt_sub_nat,digits_length,Nat.cast_mul]
  ring
 theorem mass_signedDigits (w d x : ℕ) (hx : x<2^(w*2^d)) :
    mass w (2^(w-1)) d x=((signedDigits w d x).map Int.natAbs).sum := by
  conv_lhs => rw [←digits_pack w d x]
  rw [mass_packNat w (2^(w-1)) d _ (digits_length _ _ _) (digits_bounded _ _ _ hx)]
  apply congrArg List.sum
  simp only [signedDigits,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro n hn
  simpa only [sub_add_cancel,Int.toNat_natCast] using absDiff_bias ((n:ℤ)-(2^(w-1):ℕ)) (2^(w-1)) (by omega)
#print axioms digits_pack
#print axioms digits_bounded
#print axioms spread_packNat
#print axioms unpack_signedDigits
#print axioms mass_signedDigits
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
