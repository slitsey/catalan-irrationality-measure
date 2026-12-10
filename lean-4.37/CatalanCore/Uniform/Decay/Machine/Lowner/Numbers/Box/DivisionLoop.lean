module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
open SolveAux Polynomial

variable {n : ℕ} (d : CoefficientPolynomial n) (degree : ℕ)
def divisionStep (s : CoefficientPolynomial n×CoefficientPolynomial n) (j : ℕ) :
    CoefficientPolynomial n×CoefficientPolynomial n :=
  let c := s.2.getD (degree+j) ComplexScalar.zero
  (s.1.set j c,CoefficientPolynomial.sub s.2
    (List.replicate j ComplexScalar.zero++CoefficientPolynomial.scale c d))

def divisionRun : ℕ→(CoefficientPolynomial n×CoefficientPolynomial n)→
    CoefficientPolynomial n×CoefficientPolynomial n
  | 0,s => s
  | k+1,s => divisionRun k (divisionStep d degree s k)

 theorem divisionRun_eq_fold (k : ℕ) (s : CoefficientPolynomial n×CoefficientPolynomial n) :
    divisionRun d degree k s=(List.range k).reverse.foldl (divisionStep d degree) s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa only [divisionRun,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.foldl_append,List.foldl_cons,List.foldl_nil] using ih (divisionStep d degree s k)

 theorem step_quotient (x : Fin n→ℝ) (q r : CoefficientPolynomial n) (j : ℕ)
    (hj : j<q.length) (hq : (interpret q x).coeff j=0) :
    interpret (divisionStep d degree (q,r) j).1 x=interpret q x+
      C ((interpret r x).coeff (degree+j))*X^j := by
  simp only [divisionStep]
  have hqzero : (q.getD j ComplexScalar.zero).eval x=0 := by rw [←interpret_coeff]; exact hq
  rw [interpret_set q x j _ hj,hqzero,sub_zero,←interpret_coeff r x (degree+j)]

 theorem step_remainder (x : Fin n→ℝ) (q r : CoefficientPolynomial n) (j : ℕ) :
    interpret (divisionStep d degree (q,r) j).2 x=interpret r x-
      C ((interpret r x).coeff (degree+j))*(X^j*interpret d x) := by
  simp only [divisionStep]
  rw [interpret_sub,interpret_shift,interpret_scale,←interpret_coeff]
  congr 1
  ring

 theorem step_lower_quotient_zero (x : Fin n→ℝ) (q r : CoefficientPolynomial n) (j : ℕ)
    (hj : j<q.length) (hq : ∀ i,i<j+1 → (interpret q x).coeff i=0) :
    ∀ i,i<j → (interpret (divisionStep d degree (q,r) j).1 x).coeff i=0 := by
  intro i hi
  rw [step_quotient d degree x q r j hj (hq j (by omega)),coeff_add,
    hq i (by omega),coeff_C_mul_X_pow]
  simp [show i≠j by omega]

 theorem step_high_remainder_zero (x : Fin n→ℝ) (q r : CoefficientPolynomial n) (j : ℕ)
    (hd : (interpret d x).coeff degree=1)
    (hdb : ∀ i,degree< i → (interpret d x).coeff i=0)
    (hr : ∀ i,degree+(j+1)≤ i → (interpret r x).coeff i=0) :
    ∀ i,degree+j≤ i → (interpret (divisionStep d degree (q,r) j).2 x).coeff i=0 := by
  intro i hi
  rw [step_remainder,coeff_sub,coeff_C_mul,coeff_X_pow_mul']
  rw [if_pos (show j≤ i by omega)]
  by_cases he : i=degree+j
  · subst i
    rw [Nat.add_sub_cancel_right,hd,mul_one,sub_self]
  · rw [hdb (i-j) (by omega),mul_zero,sub_zero,hr i (by omega)]

 theorem divisionRun_invariant (x : Fin n→ℝ) (p : Polynomial ℂ)
    (hd : (interpret d x).coeff degree=1)
    (hdb : ∀ i,degree< i → (interpret d x).coeff i=0)
    (k : ℕ) (q r : CoefficientPolynomial n)
    (hk : k≤q.length) (hq : ∀ i,i<k → (interpret q x).coeff i=0)
    (hr : ∀ i,degree+k≤ i → (interpret r x).coeff i=0)
    (he : p=interpret q x*interpret d x+interpret r x) :
    p=interpret (divisionRun d degree k (q,r)).1 x*interpret d x+
        interpret (divisionRun d degree k (q,r)).2 x ∧
      ∀ i,degree≤ i → (interpret (divisionRun d degree k (q,r)).2 x).coeff i=0 := by
  induction k generalizing q r with
  | zero => exact ⟨he,by simpa only [Nat.add_zero,divisionRun] using hr⟩
  | succ k ih =>
    have hj : k<q.length := by omega
    have hqe := step_quotient d degree x q r k hj (hq k (by omega))
    have hre := step_remainder d degree x q r k
    have hidentity : p=interpret (divisionStep d degree (q,r) k).1 x*interpret d x+
        interpret (divisionStep d degree (q,r) k).2 x := by
      rw [hqe,hre,he]
      ring
    have hlen : k≤(divisionStep d degree (q,r) k).1.length := by
      simp only [divisionStep,List.length_set]
      omega
    exact ih _ _ hlen (step_lower_quotient_zero d degree x q r k hj hq)
      (step_high_remainder_zero d degree x q r k hd hdb hr) hidentity

 theorem divideMonic_identity (p : CoefficientPolynomial n) (x : Fin n→ℝ)
    (hd : (interpret d x).coeff degree=1)
    (hdb : ∀ i,degree< i → (interpret d x).coeff i=0) :
    interpret p x=interpret (CoefficientPolynomial.divideMonic p d degree).1 x*interpret d x+
      interpret (CoefficientPolynomial.divideMonic p d degree).2 x := by
  let count := p.length-degree
  let start : CoefficientPolynomial n×CoefficientPolynomial n := (List.replicate count ComplexScalar.zero,p)
  have hh := divisionRun_invariant d degree x (interpret p x) hd hdb count start.1 start.2
    (by simp [start]) (by intro i hi; rw [show start.1=List.replicate count ComplexScalar.zero from rfl,interpret_replicate]; simp)
    (by intro i hi; change (interpret p x).coeff i=0; apply interpret_coeff_above; dsimp only [count] at hi; omega)
    (by simp only [start,interpret_replicate,zero_mul,zero_add])
  rw [divisionRun_eq_fold] at hh
  change interpret p x=interpret ((List.range count).reverse.foldl (divisionStep d degree) start).1 x*interpret d x+
    interpret (((List.range count).reverse.foldl (divisionStep d degree) start).2.take degree) x
  rw [interpret_take _ x degree hh.2]
  exact hh.1

#print axioms divideMonic_identity
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists


