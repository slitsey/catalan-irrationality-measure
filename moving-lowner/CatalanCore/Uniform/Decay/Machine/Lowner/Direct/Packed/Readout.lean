module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Signed
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial
 theorem sum_range_list (f : ℕ→ℕ) (s : ℕ) :
    ((List.range s).map f).sum=∑i∈Finset.range s,f i := by
  induction s with
  | zero => simp
  | succ s ih => simp [List.range_succ,Finset.sum_range_succ,ih]
/-- Exact Gaussian coefficient l1 mass from the timed binary halving readout. -/
theorem mass_polynomial (w d : ℕ) (hw : 0<w) (P : Polynomial GaussianInt)
    (hdeg : P.natDegree<2^d) (hcap : polynomialMass P<2^(w-1)) :
    mass w (2^(w-1)) d ((P.eval ((2^w:ℕ):GaussianInt)).re+(offset w d:ℕ)).toNat+
      mass w (2^(w-1)) d ((P.eval ((2^w:ℕ):GaussianInt)).im+(offset w d:ℕ)).toNat=
      polynomialMass P := by
  let re := (List.range (2^d)).map (fun i=>(P.coeff i).re)
  let im := (List.range (2^d)).map (fun i=>(P.coeff i).im)
  have hr : ∀c∈re,|c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact (coefficient_guard_of_mass (w-1) P hcap i).1
  have hi : ∀c∈im,|c|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact (coefficient_guard_of_mass (w-1) P hcap i).2
  rw [packed_real P (2^w) (2^d) hdeg,packed_imag P (2^w) (2^d) hdeg]
  rw [mass_signed w d hw re (by simp [re]) hr,mass_signed w d hw im (by simp [im]) hi]
  simp only [re,im,List.map_map,Function.comp_def,sum_range_list]
  rw [←Finset.sum_add_distrib,polynomialMass_range P (2^d) hdeg]
  rfl
 noncomputable def encode (w : ℕ) (P : Polynomial GaussianInt) : ℤ×ℤ :=
  ((P.eval ((2^w:ℕ):GaussianInt)).re,(P.eval ((2^w:ℕ):GaussianInt)).im)
 theorem cmul_encode (w : ℕ) (P Q : Polynomial GaussianInt) :
    cmul (encode w P) (encode w Q)=encode w (P*Q) := by
  simp only [encode,cmul,Polynomial.eval_mul,Zsqrtd.re_mul,Zsqrtd.im_mul]
  apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> ring
 noncomputable def productPolynomial : List (Polynomial GaussianInt)→Polynomial GaussianInt
  | [] => 1
  | P::Ps => P*productPolynomial Ps
 theorem cprod_encode (w : ℕ) (Ps : List (Polynomial GaussianInt)) :
    cprod (Ps.map (encode w))=encode w (productPolynomial Ps) := by
  induction Ps with
  | nil => simp [cprod,productPolynomial,encode]
  | cons P Ps ih => simp only [List.map_cons,cprod,productPolynomial,ih,cmul_encode]
#print axioms mass_polynomial
#print axioms cmul_encode
#print axioms cprod_encode
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
