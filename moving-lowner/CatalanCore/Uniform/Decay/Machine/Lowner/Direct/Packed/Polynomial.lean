module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Valid
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial
 theorem scalarPolynomial_degree_lt (cs : List ℤ) (hp : 0<cs.length) :
    (scalarPolynomial cs).natDegree<cs.length := by
  induction cs with
  | nil => simp at hp
  | cons c cs ih =>
    by_cases ht : cs=[]
    · subst cs
      simp [scalarPolynomial]
    · have hlen : 0<cs.length := by cases cs <;> simp_all
      have hd := ih hlen
      have hm := natDegree_mul_le (p:=(X:Polynomial GaussianInt)) (q:=scalarPolynomial cs)
      simp only [natDegree_X] at hm
      exact (natDegree_add_le (C (c:GaussianInt)) (X*scalarPolynomial cs)).trans_lt
        (max_lt_iff.mpr ⟨by simp,by simp only [List.length_cons]; omega⟩)
 theorem kernelPolynomial_degree (p : Kernel.Poly) (hc : p.valid=true) :
    (kernelPolynomial p).natDegree≤p.count-1 := by
  have h := polyFacts_of_valid p hc
  have hn : 0<p.count := by rw [h.count_eq]; omega
  have hr := scalarPolynomial_degree_lt (offsetDigits p.width p.count p.packed.1) (by simpa only [offsetDigits_length] using hn)
  have hi := scalarPolynomial_degree_lt (offsetDigits p.width p.count p.packed.2) (by simpa only [offsetDigits_length] using hn)
  rw [offsetDigits_length] at hr hi
  have hm := natDegree_mul_le (p:=C (⟨0,1⟩:GaussianInt)) (q:=scalarPolynomial (offsetDigits p.width p.count p.packed.2))
  simp only [natDegree_C,zero_add] at hm
  have ha := natDegree_add_le (scalarPolynomial (offsetDigits p.width p.count p.packed.1))
    (C (⟨0,1⟩:GaussianInt)*scalarPolynomial (offsetDigits p.width p.count p.packed.2))
  exact ha.trans (max_le (by omega) (by omega))
 theorem kernelPolynomial_mass (p : Kernel.Poly) (hc : p.valid=true) :
    polynomialMass (kernelPolynomial p)≤p.integerMass := by
  have h := polyFacts_of_valid p hc
  have hv : loadValid p.width p.depth p.packed=true := by
    change decide (p.packed.1<2^(p.width*2^p.depth) ∧ p.packed.2<2^(p.width*2^p.depth))=true
    exact decide_eq_true h.range
  have hm := load_mass p.width p.depth p.packed hv
  rw [loadPolynomial_valid p hc,loadMass_kernel] at hm
  exact hm
 theorem kernelPolynomial_encode (p : Kernel.Poly) (hc : p.valid=true) (w : ℕ) (hw : 0<w) :
    p.load w=encode w (kernelPolynomial p) := by
  have h := polyFacts_of_valid p hc
  have he := kernel_load_encode p w hw h.range.1 h.range.2
  rw [loadPolynomial_valid p hc] at he
  exact he
 noncomputable def polyValue (p : Kernel.Poly) (u : ℂ) : ℂ :=
  (kernelPolynomial p).eval₂ GaussianInt.toComplex u/(2^p.bits:ℂ)/u^p.pole
 theorem polyValue_bound (p : Kernel.Poly) (hc : p.valid=true) (u : ℂ) (hu : ‖u‖=1) :
    ‖polyValue p u‖≤(p.mass:ℝ) := by
  have h := polyFacts_of_valid p hc
  have hd : (kernelPolynomial p).natDegree<p.count := by
    have he := kernelPolynomial_degree p hc
    have hn : 0<p.count := by rw [h.count_eq]; omega
    omega
  have he := gaussian_eval_mass_range (kernelPolynomial p) p.count hd u hu.le
  rw [←polynomialMass_range _ p.count hd] at he
  have hm : ‖(kernelPolynomial p).eval₂ GaussianInt.toComplex u‖≤(p.integerMass:ℝ) :=
    he.trans (by exact_mod_cast kernelPolynomial_mass p hc)
  have hb := div_le_div_of_nonneg_right hm (by positivity : (0:ℝ)≤2^p.bits)
  simpa [polyValue,Kernel.Poly.mass,norm_div,norm_pow,hu] using hb
#print axioms kernelPolynomial_degree
#print axioms kernelPolynomial_mass
#print axioms kernelPolynomial_encode
#print axioms polyValue_bound
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
