module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.RootFamily
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.DerivativeDescriptor
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Set Filter Lowner.Integrals
open scoped Topology

theorem complex_hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {f' g' : E →L[ℝ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hnz : g x ≠ 0) :
    HasFDerivAt (fun u => f u / g u) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hi : HasFDerivAt (fun u => (g u)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    have he : (-ContinuousLinearMap.mulLeftRight ℝ ℂ (g x)⁻¹ (g x)⁻¹).comp g' =
        -(g x ^ 2)⁻¹ • g' := by
      ext v
      simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.mulLeftRight_apply,
        smul_eq_mul,pow_two]
      ring
    simpa only [he,Function.comp_def] using (hasFDerivAt_inv' (𝕜 := ℝ) hnz).comp x hg
  convert hf.mul hi using 1
  · simp only [div_eq_mul_inv,Pi.mul_def]
  · ext v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp
    <;> ring

noncomputable def integrandDifferential {n : ℕ} (A : CurveIntegral n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  fderiv ℝ (fun u => A.integrand u (Y u) t) x

theorem polynomial_path_column {n : ℕ} (p : Expression n) (x : Fin n → ℝ) (t : ℝ) (y : ℂ)
    (D : (Fin n → ℝ) →L[ℝ] ℂ) (k : Fin n) :
    (PolynomialCode.linear p x t y).comp ((ContinuousLinearMap.id ℝ _).prod D) (Pi.single k 1) =
      (PolynomialCode.parameter k p).value x t y + (PolynomialCode.radical p).value x t y * D (Pi.single k 1) := by
  change PolynomialCode.linear p x t y (Pi.single k 1,D (Pi.single k 1)) = _
  have he : (Pi.single k 1,D (Pi.single k 1)) =
      ((Pi.single k 1,0) : (Fin n → ℝ) × ℂ) + (0,D (Pi.single k 1)) := by simp
  rw [he,map_add,PolynomialCode.linear_parameter,PolynomialCode.linear_radical]

/-- The marked branch supplies the parameter derivative; no derivative data is assumed. -/
theorem integrand_hasFDerivAt {n : ℕ} (A : CurveIntegral n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : ∀ᶠ u in 𝓝 x, A.IsBranch u (Y u)) :
    HasFDerivAt (fun u => A.integrand u (Y u) t) (integrandDifferential A Y x t) x := by
  have hY := (branch_family_contDiffAt A Y x ht hy).differentiableAt (by norm_num)
  have hyx : DifferentiableAt ℝ (fun u => Y u t) x :=
    DifferentiableAt.comp (f := fun u : Fin n → ℝ => (u,t)) x hY
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hN := (PolynomialCode.hasFDerivAt_value (PolynomialCode.ofTerms A.num) x t (Y x t)).comp x
    ((hasFDerivAt_id x).prodMk hyx.hasFDerivAt)
  have hD := (PolynomialCode.hasFDerivAt_value (PolynomialCode.ofTerms A.den) x t (Y x t)).comp x
    ((hasFDerivAt_id x).prodMk hyx.hasFDerivAt)
  have hnz := (hy.self_of_nhds.2.1 t ht).2.2
  have hh := complex_hasFDerivAt_div hN hD (by
    simpa only [Function.comp_def,id_eq,PolynomialCode.ofTerms_value] using hnz)
  have hdif : DifferentiableAt ℝ (fun u => A.integrand u (Y u) t) x := by
    simpa only [Function.comp_def,id_eq,PolynomialCode.ofTerms_value,CurveIntegral.integrand] using hh.differentiableAt
  exact hdif.hasFDerivAt

theorem integrandDifferential_column {n : ℕ} (A : CurveIntegral n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : ∀ᶠ u in 𝓝 x, A.IsBranch u (Y u)) (k : Fin n) (C s : ℚ) :
    integrandDifferential A Y x t (Pi.single k 1) = (parameterDerivative A k C s).integrand x (Y x) t := by
  let P := PolynomialCode.ofTerms A.P
  let N := PolynomialCode.ofTerms A.num
  let D := PolynomialCode.ofTerms A.den
  have hY := (branch_family_contDiffAt A Y x ht hy).differentiableAt (by norm_num)
  have hyx : DifferentiableAt ℝ (fun u => Y u t) x :=
    DifferentiableAt.comp (f := fun u : Fin n → ℝ => (u,t)) x hY
      (differentiableAt_id.prodMk (differentiableAt_const t))
  let DY := fderiv ℝ (fun u => Y u t) x
  let L := (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod DY
  have hpair : HasFDerivAt (fun u => (u,Y u t)) L x := (hasFDerivAt_id x).prodMk hyx.hasFDerivAt
  have hP := (PolynomialCode.hasFDerivAt_value P x t (Y x t)).comp x hpair
  have hN := (PolynomialCode.hasFDerivAt_value N x t (Y x t)).comp x hpair
  have hD := (PolynomialCode.hasFDerivAt_value D x t (Y x t)).comp x hpair
  have h0 : (PolynomialCode.linear P x t (Y x t)).comp L = 0 := by
    have he : (fun u => P.value u t (Y u t)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hy] with u hu
      exact (PolynomialCode.ofTerms_value A.P u t (Y u t)).trans (hu.2.1 t ht).1
    exact hP.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq he)
  have hz : (PolynomialCode.parameter k P).value x t (Y x t) +
      (PolynomialCode.radical P).value x t (Y x t) * DY (Pi.single k 1) = 0 := by
    rw [← polynomial_path_column]
    exact congrArg (fun f : (Fin n → ℝ) →L[ℝ] ℂ => f (Pi.single k 1)) h0
  have hnz : D.value x t (Y x t) ≠ 0 := by
    simpa only [D,PolynomialCode.ofTerms_value] using (hy.self_of_nhds.2.1 t ht).2.2
  have hpz : (PolynomialCode.radical P).value x t (Y x t) ≠ 0 := by
    rw [radical_code_value]
    rw [← (hasDerivAt_polyVal A.P x t (Y x t)).deriv]
    exact (hy.self_of_nhds.2.1 t ht).2.1
  have hquot := complex_hasFDerivAt_div hN hD hnz
  have he : integrandDifferential A Y x t =
      ((D.value x t (Y x t))^2)⁻¹ •
       (D.value x t (Y x t) • ((PolynomialCode.linear N x t (Y x t)).comp L) -
        N.value x t (Y x t) • ((PolynomialCode.linear D x t (Y x t)).comp L)) := by
    exact (integrand_hasFDerivAt A Y x ht hy).unique
      (by simpa only [Function.comp_def,N,D,PolynomialCode.ofTerms_value,CurveIntegral.integrand] using hquot)
  rw [he,derivative_integrand_formula]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, L, polynomial_path_column]
  dsimp only [P,N,D] at hz hnz hpz ⊢
  field_simp
  linear_combination ((PolynomialCode.radical (PolynomialCode.ofTerms A.num)).value x t (Y x t) *
    (PolynomialCode.ofTerms A.den).value x t (Y x t) -
    (PolynomialCode.ofTerms A.num).value x t (Y x t) *
    (PolynomialCode.radical (PolynomialCode.ofTerms A.den)).value x t (Y x t)) * hz

#print axioms integrandDifferential_column

end CatalanCore.Uniform.Decay.Machine.SolveAux
