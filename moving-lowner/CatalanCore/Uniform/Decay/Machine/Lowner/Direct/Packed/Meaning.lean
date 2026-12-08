module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Polynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralCoefficients
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial Complex
 theorem scalarPolynomial_complex (cs : List ℤ) (u : ℂ) :
    (scalarPolynomial cs).eval₂ GaussianInt.toComplex u=cs.foldr (fun (c : ℤ) (r : ℂ)=>(c:ℂ)+u*r) 0 := by
  induction cs with
  | nil => simp [scalarPolynomial]
  | cons c cs ih =>
    simp only [scalarPolynomial,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,List.foldr_cons,ih]
    rw [map_intCast]
 theorem foldr_zip_complex (re im : List ℤ) (hlen : re.length=im.length) (u : ℂ) :
    (re.zip im).foldr (fun (c : ℤ×ℤ) (r : ℂ)=>(c.1:ℂ)+(c.2:ℂ)*I+u*r) 0=
      re.foldr (fun (c : ℤ) (r : ℂ)=>(c:ℂ)+u*r) 0+I*im.foldr (fun (c : ℤ) (r : ℂ)=>(c:ℂ)+u*r) 0 := by
  induction re generalizing im with
  | nil => have hi : im=[] := List.length_eq_zero_iff.mp hlen.symm; subst im; simp
  | cons a re ih =>
    cases im with
    | nil => simp at hlen
    | cons b im =>
      have ht : re.length=im.length := by simp only [List.length_cons] at hlen; omega
      simp only [List.zip_cons_cons,List.foldr_cons,ih im ht]
      ring
 theorem packedV_eval_loadPolynomial (v : PackedV) (u : ℂ)
    (hx : v.data.1<2^(v.width*2^v.depth)) (hy : v.data.2<2^(v.width*2^v.depth)) :
    v.eval u=(loadPolynomial v.width v.depth v.data).eval₂ GaussianInt.toComplex u/(2^v.bits:ℂ)/u^v.pole := by
  have hI : GaussianInt.toComplex (⟨0,1⟩:GaussianInt)=I := by simp [GaussianInt.toComplex_def']
  simp only [PackedV.eval,PackedV.meaning,Laurent.eval,coefficientCircuit_value]
  rw [foldr_zip_complex _ _ (by simp only [offsetDigits_length])]
  simp only [loadPolynomial,signedDigits_offsetDigits _ _ _ hx,signedDigits_offsetDigits _ _ _ hy,
    eval₂_add,eval₂_mul,eval₂_C,hI,scalarPolynomial_complex]
 theorem polyValue_packedV (p : Kernel.Poly) (hc : p.valid=true) (u : ℂ) :
    polyValue p u=(⟨p.width,p.depth,p.pole,p.bits,p.packed⟩:PackedV).eval u := by
  have h := polyFacts_of_valid p hc
  rw [packedV_eval_loadPolynomial _ u h.range.1 h.range.2,loadPolynomial_valid p hc]
  rfl
 noncomputable def polyMeaning (p : Kernel.Poly) : Laurent :=
  (⟨p.width,p.depth,p.pole,p.bits,p.packed⟩:PackedV).meaning
 theorem polyMeaning_eval (p : Kernel.Poly) (hc : p.valid=true) (u : ℂ) :
    (polyMeaning p).eval u=polyValue p u := (polyValue_packedV p hc u).symm
#print axioms scalarPolynomial_complex
#print axioms packedV_eval_loadPolynomial
#print axioms polyValue_packedV
#print axioms polyMeaning_eval
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
