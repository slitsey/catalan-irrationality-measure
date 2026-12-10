module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Product
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Done
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial Complex
 noncomputable def kernelListPolynomial (ps : List Kernel.Poly) : Polynomial GaussianInt :=
  productPolynomial (ps.map kernelPolynomial)
 theorem kernelList_encode (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true) (w : ℕ) (hw : 0<w) :
    Kernel.cprod (ps.map (fun p=>p.load w))=encode w (kernelListPolynomial ps) := by
  have he : ps.map (fun p=>p.load w)=(ps.map kernelPolynomial).map (encode w) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    exact kernelPolynomial_encode p (List.all_eq_true.mp hv p hp) w hw
  rw [←cprod_kernel,he,cprod_encode]
  rfl
 theorem kernelList_mass (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true) :
    polynomialMass (kernelListPolynomial ps)≤Kernel.productNat (ps.map Kernel.Poly.integerMass) := by
  induction ps with
  | nil =>
    have hm : polynomialMass (1:Polynomial GaussianInt)=1 := by
      simpa [gaussianMass] using polynomialMass_C (1:GaussianInt)
    simpa only [kernelListPolynomial,List.map_nil,productPolynomial,Kernel.productNat] using hm.le
  | cons p ps ih =>
    have hp : p.valid=true ∧ ps.all Kernel.Poly.valid=true := by simpa only [List.all_cons,Bool.and_eq_true] using hv
    exact (polynomialMass_mul (kernelPolynomial p) (kernelListPolynomial ps)).trans
      (Nat.mul_le_mul (kernelPolynomial_mass p hp.1) (ih hp.2))
 theorem kernelList_degree (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true) :
    (kernelListPolynomial ps).natDegree≤(ps.map (fun p=>p.count-1)).sum := by
  induction ps with
  | nil => simp [kernelListPolynomial,productPolynomial]
  | cons p ps ih =>
    have hp : p.valid=true ∧ ps.all Kernel.Poly.valid=true := by simpa only [List.all_cons,Bool.and_eq_true] using hv
    exact (natDegree_mul_le (p:=kernelPolynomial p) (q:=kernelListPolynomial ps)).trans
      (Nat.add_le_add (kernelPolynomial_degree p hp.1) (ih hp.2))
 theorem kernelPole_le_degree (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true) :
    (ps.map Kernel.Poly.pole).sum≤(ps.map (fun p=>p.count-1)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : p.valid=true ∧ ps.all Kernel.Poly.valid=true := by simpa only [List.all_cons,Bool.and_eq_true] using hv
    have h := (polyFacts_of_valid p hp.1).count_eq
    have hn : p.pole≤p.count-1 := by rw [h]; omega
    exact Nat.add_le_add hn (ih hp.2)
 theorem polynomialMass_neg (P : Polynomial GaussianInt) : polynomialMass (-P)=polynomialMass P := by
  simp only [polynomialMass,Polynomial.support_neg,Polynomial.coeff_neg,gaussianMass,
    Zsqrtd.re_neg,Zsqrtd.im_neg,Int.natAbs_neg]
 theorem residual_mass_le (P : Polynomial GaussianInt) (k tot : ℕ) :
    polynomialMass (residualPolynomial P k tot)≤polynomialMass P+2^tot := by
  have hm := polynomialMass_add P (-(monomial k ((2^tot:ℕ):GaussianInt)))
  rw [polynomialMass_neg,polynomialMass_monomial] at hm
  simpa only [residualPolynomial,sub_eq_add_neg,gaussianMass,Zsqrtd.re_natCast,Zsqrtd.im_natCast,
    Int.natAbs_natCast,Int.natAbs_zero,add_zero] using hm
 theorem residual_degree_le (P : Polynomial GaussianInt) (k tot : ℕ) :
    (residualPolynomial P k tot).natDegree≤max P.natDegree k :=
  (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_monomial_le _))
 noncomputable def kernelListValue (ps : List Kernel.Poly) (u : ℂ) : ℂ := (ps.map (fun p=>polyValue p u)).prod
 theorem kernelList_value (ps : List Kernel.Poly) (u : ℂ) (hu : u≠0) :
    (kernelListPolynomial ps).eval₂ GaussianInt.toComplex u/(2^((ps.map Kernel.Poly.bits).sum):ℂ)/u^((ps.map Kernel.Poly.pole).sum)=
      kernelListValue ps u := by
  induction ps with
  | nil => simp [kernelListPolynomial,productPolynomial,kernelListValue]
  | cons p ps ih =>
    simp only [kernelListPolynomial,productPolynomial,List.map_cons,List.sum_cons,eval₂_mul,pow_add,
      kernelListValue,List.prod_cons] at *
    rw [←ih]
    dsimp [polyValue]
    field_simp [hu]
    <;> ring
 def packedResidual (ps : List Kernel.Poly) (w : ℕ) : ℤ×ℤ :=
  let z := Kernel.cprod (ps.map (fun p=>p.load w))
  (z.1-((2^((ps.map Kernel.Poly.bits).sum+w*(ps.map Kernel.Poly.pole).sum):ℕ):ℤ),z.2)
 theorem residual_width_pos (w : ℕ) (ps : List Kernel.Poly)
    (hcap : Kernel.productNat (ps.map Kernel.Poly.integerMass)+2^((ps.map Kernel.Poly.bits).sum)<2^(w-2)) : 2<w := by
  by_contra hn
  have hz : w-2=0 := by omega
  rw [hz,pow_zero] at hcap
  have hh : 0<2^((ps.map Kernel.Poly.bits).sum) := by positivity
  omega
 theorem packedResidual_exact (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true) (w d : ℕ)
    (hd : (ps.map (fun p=>p.count-1)).sum<2^d)
    (hcap : Kernel.productNat (ps.map Kernel.Poly.integerMass)+2^((ps.map Kernel.Poly.bits).sum)<2^(w-2)) :
    Kernel.signedMass w d (packedResidual ps w)=
      polynomialMass (residualPolynomial (kernelListPolynomial ps) ((ps.map Kernel.Poly.pole).sum) ((ps.map Kernel.Poly.bits).sum)) := by
  have hw : 0<w := by have hh:=residual_width_pos w ps hcap; omega
  have hdeg := (residual_degree_le (kernelListPolynomial ps) ((ps.map Kernel.Poly.pole).sum) ((ps.map Kernel.Poly.bits).sum)).trans_lt
    (max_lt_iff.mpr ⟨(kernelList_degree ps hv).trans_lt hd,(kernelPole_le_degree ps hv).trans_lt hd⟩)
  have hm := (residual_mass_le (kernelListPolynomial ps) ((ps.map Kernel.Poly.pole).sum) ((ps.map Kernel.Poly.bits).sum)).trans_lt
    ((Nat.add_le_add_right (kernelList_mass ps hv) _).trans_lt hcap)
  have hm' : polynomialMass (residualPolynomial (kernelListPolynomial ps) ((ps.map Kernel.Poly.pole).sum) ((ps.map Kernel.Poly.bits).sum))<2^(w-1) :=
    hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold packedResidual
  rw [kernelList_encode ps hv w hw,←encode_residual]
  exact kernel_mass_polynomial w d hw _ hdeg hm'
#print axioms kernelList_encode
#print axioms kernelList_mass
#print axioms kernelList_degree
#print axioms kernelList_value
#print axioms packedResidual_exact
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
