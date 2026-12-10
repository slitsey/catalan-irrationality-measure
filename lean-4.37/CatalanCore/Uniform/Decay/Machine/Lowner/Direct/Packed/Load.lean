module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Spread
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Readout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial
 theorem polynomialMass_C (z : GaussianInt) : polynomialMass (C z)=gaussianMass z := by
  simpa only [monomial_zero_left] using polynomialMass_monomial 0 z
 noncomputable def scalarPolynomial : List ℤ→Polynomial GaussianInt
  | [] => 0
  | c::cs => C (c:GaussianInt)+X*scalarPolynomial cs
 theorem scalarPolynomial_eval (cs : List ℤ) (b : ℕ) :
    (scalarPolynomial cs).eval (b:GaussianInt)=(packInt b cs:GaussianInt) := by
  induction cs with
  | nil => simp [scalarPolynomial,packInt]
  | cons c cs ih =>
    simp only [scalarPolynomial,eval_add,eval_C,eval_mul,eval_X,ih,packInt,Int.cast_add,Int.cast_mul,Int.cast_natCast]
 noncomputable def loadPolynomial (w0 d : ℕ) (z : ℕ×ℕ) : Polynomial GaussianInt :=
  scalarPolynomial (signedDigits w0 d z.1)+C (⟨0,1⟩:GaussianInt)*scalarPolynomial (signedDigits w0 d z.2)
 theorem load_encode (w0 w d : ℕ) (z : ℕ×ℕ) (hw : 0<w)
    (hx : z.1<2^(w0*2^d)) (hy : z.2<2^(w0*2^d)) :
    load w0 w d z=encode w (loadPolynomial w0 d z) := by
  rcases z with ⟨x,y⟩
  simp only [load,unpack_signedDigits w0 w d x hw hx,unpack_signedDigits w0 w d y hw hy,
    encode,loadPolynomial,eval_add,eval_mul,eval_C,scalarPolynomial_eval]
  apply Prod.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
 theorem scalarPolynomial_mass (cs : List ℤ) :
    polynomialMass (scalarPolynomial cs)≤(cs.map Int.natAbs).sum := by
  have hC (c : ℤ) : polynomialMass (C (c:GaussianInt))=c.natAbs := by
    rw [polynomialMass_C]; simp [gaussianMass]
  have hX : polynomialMass (X:Polynomial GaussianInt)=1 := by simp [polynomialMass,gaussianMass]
  induction cs with
  | nil => simp [scalarPolynomial,polynomialMass]
  | cons c cs ih =>
    have h := (polynomialMass_add (C (c:GaussianInt)) (X*scalarPolynomial cs)).trans
      (Nat.add_le_add_left (polynomialMass_mul X (scalarPolynomial cs)) _)
    simp only [hC,hX,one_mul] at h
    exact h.trans (by simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add_left ih c.natAbs)
 def loadMass (w0 d : ℕ) (z : ℕ×ℕ) : ℕ :=
  mass w0 (2^(w0-1)) d z.1+mass w0 (2^(w0-1)) d z.2
 def loadValid (w0 d : ℕ) (z : ℕ×ℕ) : Bool := decide (z.1<2^(w0*2^d) ∧ z.2<2^(w0*2^d))
 theorem load_mass (w0 d : ℕ) (z : ℕ×ℕ) (hz : loadValid w0 d z=true) :
    polynomialMass (loadPolynomial w0 d z)≤loadMass w0 d z := by
  have hc : z.1<2^(w0*2^d) ∧ z.2<2^(w0*2^d) := of_decide_eq_true hz
  have hI : polynomialMass (C (⟨0,1⟩:GaussianInt))=1  := by rw [polynomialMass_C]; simp [gaussianMass]
  have h := (polynomialMass_add (scalarPolynomial (signedDigits w0 d z.1))
    (C (⟨0,1⟩:GaussianInt)*scalarPolynomial (signedDigits w0 d z.2))).trans
    (Nat.add_le_add_left (polynomialMass_mul _ _) _)
  rw [hI,one_mul] at h
  apply h.trans
  have hm := Nat.add_le_add (scalarPolynomial_mass (signedDigits w0 d z.1))
    (scalarPolynomial_mass (signedDigits w0 d z.2))
  simpa only [loadMass,←mass_signedDigits w0 d z.1 hc.1,←mass_signedDigits w0 d z.2 hc.2] using hm
 theorem scalarPolynomial_degree (cs : List ℤ) : (scalarPolynomial cs).natDegree≤cs.length := by
  induction cs with
  | nil => simp [scalarPolynomial]
  | cons c cs ih =>
    have hm := natDegree_mul_le (p:=(X:Polynomial GaussianInt)) (q:=scalarPolynomial cs)
    have ha := natDegree_add_le (C (c:GaussianInt)) (X*scalarPolynomial cs)
    simp only [natDegree_C,natDegree_X] at ha hm
    exact ha.trans (max_le (Nat.zero_le _) (by simpa only [List.length_cons] using hm.trans (by omega)))
 theorem load_degree (w0 d : ℕ) (z : ℕ×ℕ) : (loadPolynomial w0 d z).natDegree≤2^d := by
  have hr := scalarPolynomial_degree (signedDigits w0 d z.1)
  have hi := scalarPolynomial_degree (signedDigits w0 d z.2)
  rw [signedDigits_length] at hr hi
  have hm := natDegree_mul_le (p:=C (⟨0,1⟩:GaussianInt)) (q:=scalarPolynomial (signedDigits w0 d z.2))
  simp only [natDegree_C,zero_add] at hm
  exact (natDegree_add_le _ _).trans (max_le hr (hm.trans hi))
#print axioms scalarPolynomial_eval
#print axioms load_encode
#print axioms load_mass
#print axioms load_degree
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
