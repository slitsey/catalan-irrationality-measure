module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Digits
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing
 theorem pack_bias_cast (b q : ℕ) (cs : List ℤ) (hc : ∀c∈cs,-(q:ℤ)≤c) :
    (packNat b (cs.map (fun c=>(c+(q:ℤ)).toNat)):ℤ)=packInt b cs+(q:ℤ)*units b cs.length := by
  induction cs with
  | nil => simp [packNat,packInt,units]
  | cons c cs ih =>
    have hc0 : 0≤c+(q:ℤ) := by have h:=hc c (by simp); omega
    have hct : ∀c∈cs,-(q:ℤ)≤c := fun c h=>hc c (by simp [h])
    simp only [List.map_cons,packNat,packInt,List.length_cons,units,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Int.toNat_of_nonneg hc0,ih hct]
    ring
 theorem offset_units (w d : ℕ) (hw : 0<w) :
    offset w d=units (2^w) (2^d)*2^(w-1) := by
  have hb : 1<2^w := one_lt_pow' (by decide) (Nat.ne_of_gt hw)
  have h := congrArg (fun z=>z*2^(w-1)) (fastUnits_eq (2^w) (2^d) hb)
  simpa only [offset,fastUnits,←pow_mul] using h
 theorem mass_signed (w d : ℕ) (hw : 0<w) (cs : List ℤ) (hlen : cs.length=2^d)
    (hc : ∀c∈cs,|c|<((2^(w-1):ℕ):ℤ)) :
    mass w (2^(w-1)) d (packInt (2^w:ℕ) cs+(offset w d:ℕ)).toNat=(cs.map Int.natAbs).sum := by
  let q : ℕ := 2^(w-1)
  have hpow : 2^w=2*q := by
    dsimp [q]
    conv_lhs => rw [←Nat.sub_add_cancel (show 1≤w by omega),pow_succ]
    ring
  have hlo : ∀c∈cs,-(q:ℤ)≤c := by
    intro c ht
    have hh := (abs_lt.mp (hc c ht)).1
    exact hh.le
  have hbias := congrArg Int.toNat (pack_bias_cast (2^w) q cs hlo)
  simp only [Int.toNat_natCast] at hbias
  have ho : (offset w d:ℤ)=(q:ℤ)*(units (2^w) cs.length:ℕ) := by
    rw [offset_units w d hw,hlen]
    dsimp [q]
    push_cast
    ring
  rw [ho,←hbias]
  have hdigits : ∀x∈cs.map (fun c=>(c+(q:ℤ)).toNat),x<2^w := by
    intro x hx
    obtain ⟨c,ht,rfl⟩ := List.mem_map.mp hx
    have hh := abs_lt.mp (hc c ht)
    have he := Int.toNat_of_nonneg (by have h:=hlo c ht; omega : 0≤c+(q:ℤ))
    have hpow' : ((2^w:ℕ):ℤ)=2*(q:ℤ) := by exact_mod_cast hpow
    omega
  rw [mass_packNat w q d _ (by simpa using hlen) hdigits]
  apply congrArg List.sum
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro c ht
  exact absDiff_bias c q (hlo c ht)
#print axioms pack_bias_cast
#print axioms offset_units
#print axioms mass_signed
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
