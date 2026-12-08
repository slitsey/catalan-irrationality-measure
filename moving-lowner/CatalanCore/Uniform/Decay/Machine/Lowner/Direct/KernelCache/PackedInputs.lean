module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PackedFactorPoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelPoint
open Fast.Packing Polynomial Lowner.Integrals
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
set_option maxHeartbeats 800000
private def cap (cs : List (ℤ×ℤ)) (acc : ℕ) : ℕ := cs.foldl (fun a c => max a (max c.1.natAbs c.2.natAbs)) acc
private theorem acc_le_cap (cs : List (ℤ×ℤ)) (acc : ℕ) : acc≤cap cs acc := by
  induction cs generalizing acc with
  | nil => exact le_rfl
  | cons c cs ih => exact (le_max_left _ _).trans (ih _)
private theorem member_cap (cs : List (ℤ×ℤ)) (acc : ℕ) (c : ℤ×ℤ) (hc : c∈cs) :
    c.1.natAbs≤cap cs acc ∧ c.2.natAbs≤cap cs acc := by
  induction cs generalizing acc with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · have hm := (le_max_right acc (max c.1.natAbs c.2.natAbs)).trans (acc_le_cap ds _)
      exact ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hm⟩
    · exact ih _ hc
private theorem log_bound (n : ℕ) : n<2^(n.log2+1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) n
private def depth (n : ℕ) : ℕ := if n≤1 then 0 else (n-1).log2+1
private theorem length_depth (n : ℕ) : n≤2^depth n := by
  unfold depth
  split
  · simpa using ‹n≤1›
  · have hh := log_bound (n-1)
    omega
private theorem pack_first (b : ℕ) (cs : List (ℤ×ℤ)) :
    (packCoefficients (b : ℤ) cs).1=Fast.Packing.packInt b (cs.map Prod.fst) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [packCoefficients,Fast.Packing.packInt,List.map_cons,ih]
private theorem pack_second (b : ℕ) (cs : List (ℤ×ℤ)) :
    (packCoefficients (b : ℤ) cs).2=Fast.Packing.packInt b (cs.map Prod.snd) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [packCoefficients,Fast.Packing.packInt,List.map_cons,ih]

private theorem biased_nat (cs : List ℤ) (w d : ℕ) (hw : 0<w)
    (hn : cs.length≤2^d) (hb : ∀c∈cs,|c|<((2^(w-1):ℕ):ℤ)) :
    (Fast.Packing.packInt (2^w:ℕ) cs+(Kernel.offset w d:ℕ)).toNat=
    packNat (2^w) ((cs++List.replicate (2^d-cs.length) 0).map (fun c=>(c+((2^(w-1):ℕ):ℤ)).toNat)) := by
  let zs := cs++List.replicate (2^d-cs.length) 0
  have hz : zs.length=2^d := by simp only [zs,List.length_append,List.length_replicate]; omega
  have hlo : ∀c∈zs,-((2^(w-1):ℕ):ℤ)≤c := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (abs_lt.mp (hb c hc)).1.le
    · have he : c=0 := (List.mem_replicate.mp hc).2
      subst c
      simp
  have he := congrArg Int.toNat (Packed.pack_bias_cast (2^w) (2^(w-1)) zs hlo)
  simp only [Int.toNat_natCast,Packed.packInt_append_zeros] at he
  rw [hz] at he
  have ho := Packed.offset_units w d hw
  rw [Packed.offset_kernel] at ho
  rw [ho]
  simpa only [zs,Packed.packInt_append_zeros,Nat.cast_mul,mul_comm] using he.symm

private theorem biased_bounds (cs : List ℤ) (w : ℕ) (hw : 0<w)
    (hb : ∀c∈cs,|c|<((2^(w-1):ℕ):ℤ)) :
    ∀n∈cs.map (fun c=>(c+((2^(w-1):ℕ):ℤ)).toNat),n<2^w := by
  intro n hn
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
  have hh := abs_lt.mp (hb c hc)
  have hp : (2^w:ℕ)=2*2^(w-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel (show 1≤w by omega),pow_succ]
    ring
  have hp' : ((2^w:ℕ):ℤ)=2*((2^(w-1):ℕ):ℤ) := by exact_mod_cast hp
  omega

private theorem biased_tail (cs : List ℤ) (w d : ℕ) (hw : 0<w)
    (hn : cs.length≤2^d) (hb : ∀c∈cs,|c|<((2^(w-1):ℕ):ℤ)) :
    (Fast.Packing.packInt (2^w:ℕ) cs+(Kernel.offset w d:ℕ)).toNat >>> (w*cs.length)=
      ((2^(w*(2^d-cs.length))-1)/(2^w-1))*2^(w-1) := by
  rw [biased_nat cs w d hw hn hb,List.map_append,Packed.packNat_append,Nat.shiftRight_eq_div_pow,pow_mul]
  simp only [List.length_map,List.map_replicate,zero_add,Int.toNat_natCast]
  have hsmall : packNat (2^w) (cs.map (fun c=>(c+((2^(w-1):ℕ):ℤ)).toNat))<(2^w)^cs.length := by
    simpa only [List.length_map] using Packed.packNat_lt _ (by positivity) _ (biased_bounds cs w hw hb)
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hsmall,zero_add]
  rw [Packed.replicate_pack,Packed.geometricMask _ _ hw]
  exact Nat.mul_comm _ _

private theorem component_bound (cs : List (ℤ×ℤ)) (fst : Bool) :
    ∀c∈cs.map (fun z=>if fst then z.1 else z.2), |c|<((2^((cap cs 0).log2+2-1):ℕ):ℤ) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  have hm := member_cap cs 0 z hz
  have hl := log_bound (cap cs 0)
  rw [←Int.natCast_natAbs]
  have he : (cap cs 0).log2+2-1=(cap cs 0).log2+1 := by omega
  cases fst
  · simp only [Bool.false_eq_true,ite_false,he]
    exact_mod_cast hm.2.trans_lt hl
  · simp only [ite_true,he]
    exact_mod_cast hm.1.trans_lt hl


/-- Structural source conditions; no numerical row receipt is needed. -/
theorem packedFactor_valid (p : CoefficientData×ℚ)
    (hlen : p.1.coefficients.length=2*p.1.pole+1)
    (hsym : ∀i<p.1.coefficients.length,
      p.1.coefficients.getD i (0,0)=p.1.coefficients.getD (p.1.coefficients.length-1-i) (0,0))
    (hr : 0≤p.2) : (packedFactor p).valid=true := by
  let cs := p.1.coefficients
  let w := (cap cs 0).log2+2
  let d := depth cs.length
  have hw : 0<w := by dsimp [w]; omega
  have hn : cs.length≤2^d := length_depth cs.length
  have hb₁ := component_bound cs true
  have hb₂ := component_bound cs false
  simp only [ite_true,Bool.false_eq_true,ite_false] at hb₁ hb₂
  have ht₁ := biased_tail (cs.map Prod.fst) w d hw (by simpa using hn) hb₁
  have ht₂ := biased_tail (cs.map Prod.snd) w d hw (by simpa using hn) hb₂
  have hp : (2^w:ℤ)=((2^w:ℕ):ℤ) := by norm_cast
  have htail : (packedFactor p).packed.1 >>> (w*cs.length)=((2^(w*(2^d-cs.length))-1)/(2^w-1))*2^(w-1) ∧
      (packedFactor p).packed.2 >>> (w*cs.length)=((2^(w*(2^d-cs.length))-1)/(2^w-1))*2^(w-1) := by
    change ((packCoefficients (2^w) cs).1+(Kernel.offset w d:ℕ)).toNat >>> _=_ ∧
      ((packCoefficients (2^w) cs).2+(Kernel.offset w d:ℕ)).toNat >>> _=_
    rw [hp,pack_first,pack_second]
    simpa only [List.length_map] using And.intro ht₁ ht₂
  have hdigit (fst : Bool) (i : ℕ) (hi : i<cs.length) :
      Packed.digit w (if fst then (packedFactor p).packed.1 else (packedFactor p).packed.2) i=
      ((if fst then (cs.getD i (0,0)).1 else (cs.getD i (0,0)).2)+((2^(w-1):ℕ):ℤ)).toNat := by
    have hb := component_bound cs fst
    let zs := cs.map (fun z=>if fst then z.1 else z.2)
    have hz : zs.length=cs.length := List.length_map _
    have hb' : ∀c∈zs++List.replicate (2^d-zs.length) 0,|c|<((2^(w-1):ℕ):ℤ) := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hb c hc
      · have he := (List.mem_replicate.mp hc).2
        subst c
        simp
    have hx := Packed.packNat_getD (2^w) (by positivity) _ (biased_bounds _ w hw hb') i
    have he := biased_nat zs w d hw (by simpa [hz] using hn) hb
    have he' : (if fst then (packedFactor p).packed.1 else (packedFactor p).packed.2)=
        (Fast.Packing.packInt (2^w:ℕ) zs+(Kernel.offset w d:ℕ)).toNat := by
      cases fst
      · change ((packCoefficients (2^w) cs).2+(Kernel.offset w d:ℕ)).toNat= _
        rw [hp,pack_second]
        rfl
      · change ((packCoefficients (2^w) cs).1+(Kernel.offset w d:ℕ)).toNat= _
        rw [hp,pack_first]
        rfl
    rw [Packed.digit,Nat.shiftRight_eq_div_pow,pow_mul,he',he,hx]
    simp [zs,List.getD_eq_getElem?_getD,hi,hz,List.getElem?_append,show i<zs.length by omega]
  unfold Kernel.Poly.valid
  rw [Bool.and_eq_true]
  constructor
  · exact decide_eq_true (show 0<(packedFactor p).width ∧ _ by exact ⟨hw,hlen,hn,hr,htail⟩)
  · apply List.all_eq_true.mpr
    intro i hi
    have hi' : i<cs.length := List.mem_range.mp hi
    have hj : cs.length-1-i<cs.length := by omega
    apply decide_eq_true
    change Packed.digit w _ i=Packed.digit w _ (cs.length-1-i) ∧ Packed.digit w _ i=Packed.digit w _ (cs.length-1-i)
    have h1 := hdigit true i hi'
    have h2 := hdigit true _ hj
    have h3 := hdigit false i hi'
    have h4 := hdigit false _ hj
    simp only [ite_true,Bool.false_eq_true,ite_false] at h1 h2 h3 h4
    rw [h1,h2,h3,h4,hsym i hi']
    exact ⟨rfl,rfl⟩

#print axioms packedFactor_valid


end CatalanCore.Uniform.Decay.Machine.Direct.KernelPoint
