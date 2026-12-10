module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Basic

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- The eight excluded points, in increasing order. -/
def allEnds (e : Ends) : Fin 8 → ℂ :=
  ![(e.uL : ℂ), -1, (e.cb : ℂ), (e.s₁ : ℂ), (e.s₂ : ℂ), 1, (e.m₁ : ℂ), (e.m₂ : ℂ)]

/-- The six simple ends. -/
def simpleEnds (e : Ends) : Fin 6 → ℂ :=
  ![(e.uL : ℂ), (e.cb : ℂ), (e.s₁ : ℂ), (e.s₂ : ℂ), (e.m₁ : ℂ), (e.m₂ : ℂ)]

/-- The finite set of excluded points. -/
noncomputable def endSet (e : Ends) : Finset ℂ := by
  classical
  exact Finset.univ.image (allEnds e)

/-- The monic polynomial with a zero at every simple end. -/
def endPolynomial (e : Ends) (z : ℂ) : ℂ := ∏ j, (z - simpleEnds e j)

/-- Every end lies on the real line. -/
theorem allEnds_im (e : Ends) (j : Fin 8) : (allEnds e j).im = 0 := by
  fin_cases j <;> simp [allEnds]

theorem simpleEnds_im (e : Ends) (j : Fin 6) : (simpleEnds e j).im = 0 := by
  fin_cases j <;> simp [simpleEnds]

theorem endSet_im (e : Ends) {p : ℂ} (hp : p ∈ endSet e) : p.im = 0 := by
  classical
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact allEnds_im e j

theorem analyticAt_endPolynomial (e : Ends) (z : ℂ) : AnalyticAt ℂ (endPolynomial e) z :=
  Finset.analyticAt_fun_prod Finset.univ (fun _ _ => analyticAt_id.sub analyticAt_const)

theorem endPolynomial_ne_zero_of_nonreal (e : Ends) {z : ℂ} (hz : z.im ≠ 0) :
    endPolynomial e z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply sub_ne_zero.mpr
  intro heq
  exact hz (heq ▸ simpleEnds_im e j)

/-- A real point outside the eight ends belongs to an interval. -/
theorem exists_interval_of_not_mem_endSet (e : Ends) (x : ℝ) (hx : (x : ℂ) ∉ endSet e) :
    ∃ I, x ∈ e.interval I := by
  classical
  have hne (j : Fin 8) : (x : ℂ) ≠ allEnds e j := by
    intro heq
    apply hx
    rw [heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have h0 := hne 0
  have h1 := hne 1
  have h2 := hne 2
  have h3 := hne 3
  have h4 := hne 4
  have h5 := hne 5
  have h6 := hne 6
  have h7 := hne 7
  norm_num [allEnds] at h0 h1 h2 h3 h4 h5 h6 h7
  have h1real : x ≠ (-1 : ℝ) := by
    intro heq
    apply h1
    simp [heq]
  by_cases a : x < e.uL
  · exact ⟨0, a⟩
  by_cases b : x < -1
  · refine ⟨1, ?_⟩; change e.uL < x ∧ x < -1; constructor <;> order
  by_cases c : x < e.cb
  · refine ⟨2, ?_⟩; change -1 < x ∧ x < e.cb; constructor <;> order
  by_cases d : x < e.s₁
  · refine ⟨3, ?_⟩; change e.cb < x ∧ x < e.s₁; constructor <;> order
  by_cases f : x < e.s₂
  · refine ⟨4, ?_⟩; change e.s₁ < x ∧ x < e.s₂; constructor <;> order
  by_cases g : x < 1
  · refine ⟨5, ?_⟩; change e.s₂ < x ∧ x < 1; constructor <;> order
  by_cases h : x < e.m₁
  · refine ⟨6, ?_⟩; change 1 < x ∧ x < e.m₁; constructor <;> order
  by_cases i : x < e.m₂
  · refine ⟨7, ?_⟩; change e.m₁ < x ∧ x < e.m₂; constructor <;> order
  refine ⟨8, ?_⟩
  change e.m₂ < x
  order

/-- Every excluded point has its prescribed row of endpoint orders. -/
theorem exists_endOrder_of_mem_endSet (e : Ends) {x : ℂ} (hx : x ∈ endSet e) :
    ∃ p ∈ e.endOrder, (p.1 : ℂ) = x := by
  classical
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  fin_cases j <;> simp [Ends.endOrder, allEnds]

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero



