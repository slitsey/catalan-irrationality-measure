module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientArrays
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.ComposedBranch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBranch

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals.Coefficients
open Filter Set
open scoped BigOperators Topology

namespace ComplexScalar

noncomputable def differential {n : ℕ} (a : ComplexScalar n) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (a.re.differential x)+(a.im.differential x).smulRight Complex.I

theorem hasFDerivAt {n : ℕ} (a : ComplexScalar n) (x : Fin n → ℝ) :
    HasFDerivAt a.eval (a.differential x) x := by
  have hr := Complex.ofRealCLM.hasFDerivAt.comp x (a.re.hasFDerivAt x)
  have hi := (a.im.hasFDerivAt x).smul_const Complex.I
  convert hr.add hi using 1 <;> first | rfl | (ext u <;> simp [eval,differential,Pi.add_def,Function.comp_def,Complex.real_smul])

theorem differential_column {n : ℕ} (a : ComplexScalar n) (x : Fin n → ℝ) (j : Fin n) :
    a.differential x (Pi.single j 1)=(a.derivative j).eval x := by
  simp [differential,derivative,eval,Scalar.differential_column,Complex.real_smul]

end ComplexScalar

namespace CoefficientPolynomial

noncomputable def differential {n : ℕ} : CoefficientPolynomial n → (Fin n → ℝ) → ℝ → ((Fin n → ℝ) →L[ℝ] ℂ)
  | [],_,_ => 0
  | a::p,x,t => a.differential x+(t : ℂ) • differential p x t

theorem hasFDerivAt {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    HasFDerivAt (fun u => p.eval u t) (p.differential x t) x := by
  induction p with
  | nil => exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x
  | cons a p ih =>
    simpa only [eval,differential,Pi.add_def] using (a.hasFDerivAt x).add (ih.const_mul (t : ℂ))

theorem differential_column {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    p.differential x t (Pi.single j 1)=(p.derivative j).eval x t := by
  induction p with
  | nil => simp [differential,derivative,eval]
  | cons a p ih =>
    simp [differential,derivative,eval,ComplexScalar.differential_column,ih,smul_eq_mul]

theorem eval_ofFn {n m : ℕ} (cs : Fin m → ComplexScalar n) (x : Fin n → ℝ) (t : ℝ) :
    eval (List.ofFn cs) x t=∑ k : Fin m,(cs k).eval x*(t : ℂ)^k.val := by
  induction m with
  | zero => simp [eval]
  | succ m ih =>
    rw [List.ofFn_succ,eval,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [pow_succ]
    ring

theorem eval_eq_sum {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    p.eval x t=∑ k : Fin p.length,(p.get k).eval x*(t : ℂ)^k.val := by
  simpa only [List.ofFn_get] using eval_ofFn (fun k : Fin p.length => p.get k) x t

end CoefficientPolynomial

namespace CoefficientSlot

theorem blockValue_eq_polynomial {n : ℕ} (S : CoefficientSlot n) (b : Block)
    (x : Fin n → ℝ) (t : ℝ) :
    blockValue S.layout b (S.map x) t=(S.polynomial b).eval x t := by
  rw [polynomial,CoefficientPolynomial.eval_ofFn]
  unfold blockValue
  rw [← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro k hk
  simp [coefficient,map,ComplexScalar.eval]

theorem map_contDiff {n : ℕ} (S : CoefficientSlot n) : ContDiff ℝ 1 S.map := by
  apply contDiff_pi.mpr
  intro k
  exact (S.coefficients k).contDiff

theorem branch_contDiffAt {n : ℕ} (S : CoefficientSlot n) (Y : (Fin n → ℝ) → ℝ → ℂ)
    (x : Fin n → ℝ) {t : ℝ} (ht : t∈Set.Ioo (0 : ℝ) 1)
    (hy : ∀ᶠ u in 𝓝 x,S.descriptor.IsBranch (S.map u) (Y u)) :
    ContDiffAt ℝ 1 (fun p : (Fin n → ℝ) × ℝ => Y p.1 p.2) (x,t) :=
  branch_family_contDiffAt_map S.descriptor S.map S.map_contDiff Y x ht hy

end CoefficientSlot

#print axioms ComplexScalar.differential_column
#print axioms CoefficientSlot.blockValue_eq_polynomial
#print axioms CoefficientSlot.branch_contDiffAt

end CatalanCore.Uniform.Decay.Machine.SolveAux
