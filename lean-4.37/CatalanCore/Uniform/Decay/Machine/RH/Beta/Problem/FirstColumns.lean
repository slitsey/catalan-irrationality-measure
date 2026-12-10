module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootContinuation
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootInfinity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Complex

theorem cutSq_squared (τ : ℂ) : cutSq τ ^ 2 = τ ^ 2 - 1 := by
  unfold cutSq
  simp only [mul_pow, LownerSheet.sqrt_square, I_sq]
  ring

theorem negativeSq_squared (τ : ℂ) : negativeSq τ ^ 2 = τ ^ 2 - 1 := by
  unfold negativeSq
  simp only [mul_pow, neg_sq, LownerSheet.sqrt_square]
  ring

theorem branches_product {τ q : ℂ} (hq : q ^ 2 = τ ^ 2 - 1) :
    (τ - q) * (τ + q) = 1 := by
  calc
    _ = τ ^ 2 - q ^ 2 := by ring
    _ = 1 := by rw [hq]; ring

noncomputable def branchPair (P q : ℂ → ℂ) (τ : ℂ) : Fin 2 → ℂ :=
  ![P (τ + q τ), P (τ - q τ)]

noncomputable def firstColumns (P : ℂ → ℂ) (τ : ℂ) : Fin 2 → ℂ :=
  ![P (z₂ τ), P (z₁ τ)]

theorem analyticAt_branchPair {P q : ℂ → ℂ} {x : ℂ}
    (hP : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ P z) (hq : AnalyticAt ℂ q x)
    (hsq : q x ^ 2 = x ^ 2 - 1) : AnalyticAt ℂ (branchPair P q) x := by
  have hp := branches_product hsq
  have h₁ : x + q x ≠ 0 := right_ne_zero_of_mul_eq_one hp
  have h₂ : x - q x ≠ 0 := left_ne_zero_of_mul_eq_one hp
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · change AnalyticAt ℂ (fun y : ℂ => P (y + q y)) x
    exact (hP _ h₁).comp (f := fun y : ℂ => y + q y) (analyticAt_id.add hq)
  · change AnalyticAt ℂ (fun y : ℂ => P (y - q y)) x
    exact (hP _ h₂).comp (f := fun y : ℂ => y - q y) (analyticAt_id.sub hq)

theorem analyticAt_sq_positive {x : ℝ} (hx : 1 < x) : AnalyticAt ℂ sq (x : ℂ) := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (z - 1)) (x : ℂ) :=
    analyticAt_sqrt_comp (analyticAt_id.sub analyticAt_const) (Or.inl (by simp; linarith))
  have h₂ : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (z + 1)) (x : ℂ) :=
    analyticAt_sqrt_comp (analyticAt_id.add analyticAt_const) (Or.inl (by simp; linarith))
  have hh := h₁.mul h₂
  have heq : sq = fun z => Complex.sqrt (z - 1) * Complex.sqrt (z + 1) := funext sq_eq_sqrt
  rw [heq]
  exact hh

theorem firstColumns_cut {P : ℂ → ℂ} (hP : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ P z)
    {x : ℝ} (hx : -1 < x ∧ x < 1) :
    ∃ F : ℂ → Fin 2 → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → firstColumns P z = F z) ∧
      (z.im < 0 → ![firstColumns P z 1, firstColumns P z 0] = F z) := by
  refine ⟨branchPair P cutSq, analyticAt_branchPair hP (analyticAt_cutSq hx) (cutSq_squared _), ?_⟩
  intro z
  constructor
  · intro hz
    simp only [firstColumns, branchPair, z₁, z₂, sq_upper z hz]
  · intro hz
    simp [firstColumns, branchPair, z₁, z₂, sq_lower z hz, sub_eq_add_neg]

theorem firstColumns_negative {P : ℂ → ℂ} (hP : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ P z)
    {x : ℝ} (hx : x < -1) :
    ∃ F : ℂ → Fin 2 → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → firstColumns P z = F z) ∧
      (z.im < 0 → firstColumns P z = F z) := by
  refine ⟨branchPair P negativeSq,
    analyticAt_branchPair hP (analyticAt_negativeSq hx) (negativeSq_squared _), ?_⟩
  intro z
  constructor
  · intro hz
    simp only [firstColumns, branchPair, z₁, z₂, sq_eq_negativeSq_upper z hz]
  · intro hz
    simp only [firstColumns, branchPair, z₁, z₂, sq_eq_negativeSq_lower z hz]

theorem analyticAt_firstColumns_positive {P : ℂ → ℂ}
    (hP : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ P z) {x : ℝ} (hx : 1 < x) :
    AnalyticAt ℂ (firstColumns P) (x : ℂ) :=
  analyticAt_branchPair hP (analyticAt_sq_positive hx) (sq_squared _)

#print axioms firstColumns_cut
#print axioms firstColumns_negative

end CatalanCore.Uniform.Decay.Machine.RH.Beta
