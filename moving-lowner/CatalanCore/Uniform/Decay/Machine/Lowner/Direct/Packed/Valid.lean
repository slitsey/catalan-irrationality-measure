module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Access
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial
 def digit (w x i : ℕ) : ℕ := (x >>> (w*i))%2^w
structure PolyFacts (p : Kernel.Poly) : Prop where
  width_pos : 0<p.width
  count_eq : p.count=2*p.pole+1
  count_le : p.count≤2^p.depth
  radius_nonneg : 0≤p.radius
  tail_re : p.packed.1 >>> (p.width*p.count)=
    ((2^(p.width*(2^p.depth-p.count))-1)/(2^p.width-1))*2^(p.width-1)
  tail_im : p.packed.2 >>> (p.width*p.count)=
    ((2^(p.width*(2^p.depth-p.count))-1)/(2^p.width-1))*2^(p.width-1)
  symmetry : ∀i < p.count,digit p.width p.packed.1 i=digit p.width p.packed.1 (p.count-1-i) ∧
    digit p.width p.packed.2 i=digit p.width p.packed.2 (p.count-1-i)
 theorem polyFacts_of_valid (p : Kernel.Poly) (hc : p.valid=true) : PolyFacts p := by
  unfold Kernel.Poly.valid at hc
  dsimp only at hc
  simp only [Bool.and_eq_true] at hc
  have ha := of_decide_eq_true hc.1
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi))
 theorem geometricMask (w n : ℕ) (hw : 0<w) :
    (2^(w*n)-1)/(2^w-1)=units (2^w) n := by
  simpa only [fastUnits,←pow_mul] using fastUnits_eq (2^w) n (one_lt_pow' (by decide) (Nat.ne_of_gt hw))
 theorem half_lt_base (w : ℕ) (hw : 0<w) : 2^(w-1)<2^w := by
  exact Nat.pow_lt_pow_right (by decide) (by omega)
 theorem replicate_pack (b q n : ℕ) : packNat b (List.replicate n q)=q*units b n := by
  induction n with
  | zero => simp [packNat,units]
  | succ n ih => simp only [List.replicate_succ,packNat,units,ih]; ring
 theorem mask_bound (w n : ℕ) (hw : 0<w) : units (2^w) n*2^(w-1)<(2^w)^n := by
  have h := packNat_lt (2^w) (by positivity) (List.replicate n (2^(w-1))) (by
    intro z hz
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
    exact half_lt_base w hw)
  simpa only [List.length_replicate,replicate_pack,Nat.mul_comm] using h
 theorem tail_range (w n c x : ℕ) (hw : 0<w) (hc : c≤n)
    (ht : x >>> (w*c)=((2^(w*(n-c))-1)/(2^w-1))*2^(w-1)) : x<2^(w*n) := by
  rw [geometricMask w (n-c) hw,Nat.shiftRight_eq_div_pow] at ht
  have hh : x/2^(w*c)<2^(w*(n-c)) := by
    rw [ht]
    simpa only [←pow_mul] using mask_bound w (n-c) hw
  have hx := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^(w*c))).mp hh
  have he : 2^(w*(n-c))*2^(w*c)=2^(w*n) := by
    rw [←pow_add,←Nat.mul_add,Nat.sub_add_cancel hc]
  simpa only [he] using hx
 theorem PolyFacts.range {p : Kernel.Poly} (h : PolyFacts p) :
    p.packed.1<2^(p.width*2^p.depth) ∧ p.packed.2<2^(p.width*2^p.depth) :=
  ⟨tail_range _ _ _ _ h.width_pos h.count_le h.tail_re,tail_range _ _ _ _ h.width_pos h.count_le h.tail_im⟩
 theorem offsetDigits_append (w n m x : ℕ) :
    offsetDigits w (n+m) x=offsetDigits w n x++offsetDigits w m (x/(2^w)^n) := by
  induction n generalizing x with
  | zero => simp [offsetDigits]
  | succ n ih =>
    simp only [Nat.succ_add,offsetDigits,List.cons_append,ih,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]
 theorem offsetDigits_zeroBias (w n : ℕ) (hw : 0<w) :
    offsetDigits w n (units (2^w) n*2^(w-1))=List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : units (2^w) (n+1)*2^(w-1)=2^(w-1)+2^w*(units (2^w) n*2^(w-1)) := by
      simp only [units]; ring
    rw [offsetDigits,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (half_lt_base w hw),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (half_lt_base w hw),zero_add,ih]
    simp [List.replicate_succ]
 theorem tail_padding (w n c x : ℕ) (hw : 0<w) (hc : c≤n)
    (ht : x >>> (w*c)=((2^(w*(n-c))-1)/(2^w-1))*2^(w-1)) :
    offsetDigits w n x=offsetDigits w c x++List.replicate (n-c) 0 := by
  have hn : n=c+(n-c) := by omega
  rw [geometricMask w (n-c) hw,Nat.shiftRight_eq_div_pow,pow_mul] at ht
  conv_lhs => rw [hn,offsetDigits_append]
  rw [ht,offsetDigits_zeroBias w (n-c) hw]
 theorem scalarPolynomial_zeros (n : ℕ) : scalarPolynomial (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,scalarPolynomial,ih]
 theorem scalarPolynomial_append_zeros (cs : List ℤ) (n : ℕ) :
    scalarPolynomial (cs++List.replicate n 0)=scalarPolynomial cs := by
  induction cs with
  | nil => simp only [List.nil_append,scalarPolynomial_zeros,scalarPolynomial]
  | cons c cs ih => simp only [List.cons_append,scalarPolynomial,ih]
 noncomputable def kernelPolynomial (p : Kernel.Poly) : Polynomial GaussianInt :=
  scalarPolynomial (offsetDigits p.width p.count p.packed.1)+
    C (⟨0,1⟩:GaussianInt)*scalarPolynomial (offsetDigits p.width p.count p.packed.2)
 theorem loadPolynomial_valid (p : Kernel.Poly) (hc : p.valid=true) :
    loadPolynomial p.width p.depth p.packed=kernelPolynomial p := by
  have h := polyFacts_of_valid p hc
  have hr := tail_padding p.width (2^p.depth) p.count p.packed.1 h.width_pos h.count_le h.tail_re
  have hi := tail_padding p.width (2^p.depth) p.count p.packed.2 h.width_pos h.count_le h.tail_im
  simp only [loadPolynomial,kernelPolynomial,signedDigits_offsetDigits _ _ _ h.range.1,
    signedDigits_offsetDigits _ _ _ h.range.2,hr,hi,scalarPolynomial_append_zeros]
#print axioms polyFacts_of_valid
#print axioms PolyFacts.range
#print axioms tail_padding
#print axioms loadPolynomial_valid
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
