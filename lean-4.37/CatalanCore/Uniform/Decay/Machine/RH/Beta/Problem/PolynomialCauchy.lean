module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ThirdJump
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.EndpointVanish
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowInfinity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ChebyshevDifference

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix Filter Topology Set Bornology

noncomputable def polynomialCauchy {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (z : ℂ) : ℂ :=
  ∑ r : Fin p.n, x r * rowCauchy p t k ((r : ℤ) - p.g) z

noncomputable def polynomialRowThree {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (z : ℂ) : Fin 4 → ℂ :=
  ![(branchPolynomial x).eval (z₂ z), (branchPolynomial x).eval (z₁ z), polynomialCauchy t k x z, 0]

theorem polynomialRowThree_eq_sum {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (z : ℂ) :
    polynomialRowThree t k x z = ∑ r : Fin p.n, x r • powerRowThree p t k (r : ℤ) z := by
  funext i
  fin_cases i <;>
    simp [polynomialRowThree, powerRowThree, eval_branchPolynomial, polynomialCauchy,
      Finset.sum_apply, smul_eq_mul, zpow_natCast]

theorem polynomialRowThree_jump_sum {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (z : ℂ) (a : ℝ) :
    (polynomialRowThree t k x z ᵥ* jump p t k a z) 2 =
      ∑ r : Fin p.n, x r * (powerRowThree p t k (r : ℤ) z ᵥ* jump p t k a z) 2 := by
  rw [polynomialRowThree_eq_sum]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem polynomialCauchy_holo {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) :
    DifferentiableOn ℂ (polynomialCauchy t k x) {z | z.im ≠ 0} := by
  change DifferentiableOn ℂ (fun z => ∑ r : Fin p.n, x r * rowCauchy p t k ((r : ℤ) - p.g) z) _
  apply DifferentiableOn.fun_sum
  intro r _
  exact (differentiableOn_rowCauchy hp t k _ (by omega) (by have hr := r.isLt; omega)).const_mul (x r)

theorem tendsto_polynomialCauchy_zero {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) :
    Tendsto (polynomialCauchy t k x) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  change Tendsto (fun z => ∑ r : Fin p.n, x r * rowCauchy p t k ((r : ℤ) - p.g) z) _ _
  simpa only [mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun (r : Fin p.n) _ =>
      (tendsto_rowCauchy_zero hp t k ((r : ℤ) - p.g) (by omega) (by have hr := r.isLt; omega)).const_mul (x r))

theorem polynomialCauchy_endpoint_pole_vanish {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * polynomialCauchy t k x z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun (r : Fin p.n) _ =>
    (rowCauchy_endpoint_pole_vanish hp t k ((r : ℤ) - p.g) (by omega)
      (by have hr := r.isLt; omega) hc).const_mul (x r))
  simp only [mul_zero, Finset.sum_const_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    unfold polynomialCauchy
    change (∑ r : Fin p.n, x r * ((z - (c : ℂ)) * rowCauchy p t k ((r : ℤ) - p.g) z)) =
      (z - (c : ℂ)) * ∑ r : Fin p.n, x r * rowCauchy p t k ((r : ℤ) - p.g) z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring)

theorem polynomialCauchy_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ)
    {a : ℝ} (hn : a ≠ -1) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → polynomialCauchy t k x z = F z) ∧
      (z.im < 0 → (polynomialRowThree t k x z ᵥ* jump p t k a z) 2 = F z) := by
  classical
  choose F hF hrel using (fun r : Fin p.n =>
    rowCauchy_jump_power hp t k (r : ℤ) (by omega) (by have hr := r.isLt; omega) hn h0 h1)
  have hFa : AnalyticAt ℂ (fun z => ∑ r : Fin p.n, x r * F r z) (a : ℂ) :=
    Finset.univ.analyticAt_fun_sum (fun r _ => analyticAt_const.mul (hF r))
  refine ⟨fun z => ∑ r : Fin p.n, x r * F r z, hFa, ?_⟩
  have hall := eventually_all.mpr hrel
  filter_upwards [hall] with z hz
  constructor
  · intro hi
    unfold polynomialCauchy
    apply Finset.sum_congr rfl
    intro r _
    rw [(hz r).1 hi]
  · intro hi
    rw [polynomialRowThree_jump_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [(hz r).2 hi]

#print axioms polynomialCauchy_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
