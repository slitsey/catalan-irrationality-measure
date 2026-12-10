module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing
 theorem packNat_append (b : ℕ) (xs ys : List ℕ) :
    packNat b (xs++ys)=packNat b xs+b^xs.length*packNat b ys := by
  induction xs with
  | nil => simp [packNat]
  | cons x xs ih => simp only [List.cons_append,packNat,ih,List.length_cons,pow_succ]; ring
 theorem packNat_lt (b : ℕ) (hb : 0<b) (xs : List ℕ) (hx : ∀x∈xs,x<b) :
    packNat b xs<b^xs.length := by
  induction xs with
  | nil => simp [packNat]
  | cons x xs ih =>
    have h0 := hx x (by simp)
    have h1 := ih (fun y hy=>hx y (by simp [hy]))
    simp only [packNat,List.length_cons,pow_succ]
    nlinarith
 theorem absDiff_bias (c : ℤ) (q : ℕ) (hc : -(q:ℤ)≤c) :
    absDiff (c+(q:ℤ)).toNat q=c.natAbs := by
  have he : ((c+(q:ℤ)).toNat:ℤ)=c+q := Int.toNat_of_nonneg (by omega)
  have ha := Int.natCast_natAbs c
  unfold absDiff
  by_cases h : 0≤c
  · rw [abs_of_nonneg h] at ha
    omega
  · rw [abs_of_neg (by omega)] at ha
    omega
 theorem mass_packNat (w q d : ℕ) (xs : List ℕ) (hlen : xs.length=2^d)
    (hx : ∀x∈xs,x<2^w) :
    mass w q d (packNat (2^w) xs)=(xs.map (fun x=>absDiff x q)).sum := by
  induction d generalizing xs with
  | zero =>
    have hl : xs.length=1 := by simpa using hlen
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
    simp [mass,packNat]
  | succ d ih =>
    let lo := xs.take (2^d)
    let hi := xs.drop (2^d)
    have hpow : 2^(d+1)=2^d+2^d := by omega
    have hlo : lo.length=2^d := by simp [lo,List.length_take,hlen,hpow]
    have hhi : hi.length=2^d := by simp [hi,List.length_drop,hlen,hpow]
    have hxl : ∀x∈lo,x<2^w := fun x ht=>hx x (List.mem_of_mem_take ht)
    have hxh : ∀x∈hi,x<2^w := fun x ht=>hx x (List.mem_of_mem_drop ht)
    have hs : lo++hi=xs := List.take_append_drop _ _
    have hb : 0<2^w := by positivity
    have hlb : packNat (2^w) lo<2^(w*2^d) := by
      simpa only [hlo,←pow_mul] using packNat_lt (2^w) hb lo hxl
    have he : packNat (2^w) xs=packNat (2^w) lo+2^(w*2^d)*packNat (2^w) hi := by
      rw [←hs,packNat_append,hlo,←pow_mul]
    have hmod : packNat (2^w) xs%2^(w*2^d)=packNat (2^w) lo := by
      rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlb]
    have hdiv : packNat (2^w) xs >>> (w*2^d)=packNat (2^w) hi := by
      rw [Nat.shiftRight_eq_div_pow,he,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlb,zero_add]
    rw [mass,hmod,hdiv,ih lo hlo hxl,ih hi hhi hxh,←List.sum_append,←List.map_append,hs]
#print axioms packNat_append
#print axioms packNat_lt
#print axioms absDiff_bias
#print axioms mass_packNat
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
