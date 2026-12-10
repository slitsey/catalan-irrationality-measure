module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelPoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Decode
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Valid
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FactorPayload
public import Mathlib.Data.Nat.Log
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

private theorem biased_component (cs : List ℤ) (w d : ℕ) (hw : 0<w)
    (hlen : cs.length≤2^d) (hb : ∀c∈cs,|c|<((2^(w-1):ℕ):ℤ)) :
    Packed.signedDigits w d (Fast.Packing.packInt (2^w:ℕ) cs+(Kernel.offset w d:ℕ)).toNat=
      cs++List.replicate (2^d-cs.length) 0 := by
  have hh := Packed.signedDigits_biased w d hw (cs++List.replicate (2^d-cs.length) 0)
    (by simp only [List.length_append,List.length_replicate]; omega) (by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hb c hc
      · have hz : c=0 := (List.mem_replicate.mp hc).2
        subst c
        simp)
  simpa only [Packed.packInt_append_zeros,Packed.offset_kernel] using hh

private theorem packed_factor_decode (p : CoefficientData×ℚ) :
    Packed.loadPolynomial (packedFactor p).width (packedFactor p).depth (packedFactor p).packed=
      Packed.scalarPolynomial (p.1.coefficients.map Prod.fst)+
        C (⟨0,1⟩:GaussianInt)*Packed.scalarPolynomial (p.1.coefficients.map Prod.snd) := by
  let cs := p.1.coefficients
  let w := (cap cs 0).log2+2
  let d := depth cs.length
  have hw : 0<w := by dsimp [w]; omega
  have hn : cs.length≤2^d := length_depth cs.length
  have hr : ∀c∈cs.map Prod.fst,|c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    have hnat : z.1.natAbs<2^(w-1) := (member_cap cs 0 z hz).1.trans_lt (by simpa [w] using log_bound (cap cs 0))
    rw [←Int.natCast_natAbs]
    exact_mod_cast hnat
  have hi : ∀c∈cs.map Prod.snd,|c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    have hnat : z.2.natAbs<2^(w-1) := (member_cap cs 0 z hz).2.trans_lt (by simpa [w] using log_bound (cap cs 0))
    rw [←Int.natCast_natAbs]
    exact_mod_cast hnat
  have hre := biased_component (cs.map Prod.fst) w d hw (by simpa using hn) hr
  have him := biased_component (cs.map Prod.snd) w d hw (by simpa using hn) hi
  change Packed.scalarPolynomial (Packed.signedDigits w d ((packCoefficients (2^w) cs).1+(Kernel.offset w d:ℕ)).toNat)+
    C (⟨0,1⟩:GaussianInt)*Packed.scalarPolynomial (Packed.signedDigits w d ((packCoefficients (2^w) cs).2+(Kernel.offset w d:ℕ)).toNat)=_
  have hpow : (2^w : ℤ)=((2^w : ℕ) : ℤ) := by norm_cast
  rw [hpow,pack_first,pack_second,hre,him,Packed.scalarPolynomial_append_zeros,Packed.scalarPolynomial_append_zeros]

private theorem pair_polynomial_eval (cs : List (ℤ×ℤ)) (u : ℂ) :
    (Packed.scalarPolynomial (cs.map Prod.fst)+C (⟨0,1⟩:GaussianInt)*Packed.scalarPolynomial (cs.map Prod.snd)).eval₂ GaussianInt.toComplex u=
      (coefficientCircuit cs).evaluate GaussianInt.toComplex u := by
  induction cs with
  | nil => simp [Packed.scalarPolynomial,coefficientCircuit,Circuit.evaluate]
  | cons c cs ih =>
    simp only [List.map_cons,Packed.scalarPolynomial,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
      coefficientCircuit,Circuit.evaluate]
    have ht := ih
    simp only [eval₂_add,eval₂_mul,eval₂_C] at ht
    simp only [GaussianInt.toComplex_def',map_intCast] at *
    rw [←ht]
    push_cast
    ring

theorem packedFactor_meaning (p : CoefficientData×ℚ) (u : ℂ) :
    meaning (packedFactor p) u=(factorPayloadBall p).eval u := by
  simp only [meaning,packed_factor_decode,pair_polynomial_eval]
  rfl

#print axioms packedFactor_meaning
theorem packedFactor_point (p : CoefficientData×ℚ) :
    Coefficients.normalizer (packedFactor p).point=(factorPayloadBall p).eval Complex.I := by
  rw [point_eval]
  simp only [meaning,packed_factor_decode,pair_polynomial_eval]
  rfl

theorem packedV_point (v : PackedV) (hv : v.kernel.valid=true) :
    Coefficients.normalizer v.kernel.point=v.eval Complex.I := by
  have hb := (Packed.polyFacts_of_valid v.kernel hv).range
  change v.data.1<2^(v.width*2^v.depth) ∧ v.data.2<2^(v.width*2^v.depth) at hb
  let re := offsetDigits v.width (2^v.depth) v.data.1
  let im := offsetDigits v.width (2^v.depth) v.data.2
  have hr : (re.zip im).map Prod.fst=re := by
    simp [re,im,List.map_fst_zip,Packed.offsetDigits_length]
  have hi : (re.zip im).map Prod.snd=im := by
    simp [re,im,List.map_snd_zip,Packed.offsetDigits_length]
  have hl : (Packed.loadPolynomial v.width v.depth v.data).eval₂ GaussianInt.toComplex Complex.I=
      (coefficientCircuit (re.zip im)).evaluate GaussianInt.toComplex Complex.I := by
    rw [Packed.loadPolynomial,Packed.signedDigits_offsetDigits _ _ _ hb.1,Packed.signedDigits_offsetDigits _ _ _ hb.2]
    rw [←pair_polynomial_eval,hr,hi]
  rw [point_eval]
  change (Packed.loadPolynomial v.width v.depth v.data).eval₂ GaussianInt.toComplex Complex.I/(2^v.bits : ℂ)/Complex.I^v.pole=
    (coefficientCircuit (re.zip im)).evaluate GaussianInt.toComplex Complex.I/(2^v.bits : ℂ)/Complex.I^v.pole
  rw [hl]

#print axioms packedFactor_point
#print axioms packedV_point
end CatalanCore.Uniform.Decay.Machine.Direct.KernelPoint
