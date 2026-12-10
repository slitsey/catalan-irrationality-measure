module

public import CatalanCore.Uniform.Content.Generic.UR.DensityModel

@[expose] public section

/-!
# Density, pointwise cut and a bound for the cell ladder (hbd on windows, C01 step 9)

`CellModel` states positivity of the weights and the capacity on the open cell.  The density is also
evaluated at the structural breakpoints, so these pointwise versions hold at any `y` where the two facts
hold (the closed cell): `cut_exists_at`, and `phi_bdd_at`: the ladder at the cut is bounded by an explicit
constant depending on the model and on `|y| ≤ R` only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set

namespace CatalanCore.Uniform.Content.Generic.UR

namespace CellModel

variable {ι : Type} [Fintype ι] (M : CellModel ι)

lemma N_mono_at {y : ℝ} (hW : ∀ i, 0 ≤ (M.wa i : ℝ) + M.wb i * y) : Monotone (fun v => M.N v y) := by
  intro a b hab
  unfold N
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast M.n_mono i hab) (hW i)

open Classical in
/-- Pointwise cut existence: the facts needed hold at `y`. -/
theorem cut_exists_at {y : ℝ} (hW : ∀ i, 0 ≤ (M.wa i : ℝ) + M.wb i * y)
    (hhi : (M.H : ℝ) ≤ M.N M.vhi y) :
    ∃ c : ℤ, M.vlo ≤ c ∧ c ≤ M.vhi ∧ IsCutF (fun v => M.N v y) (M.H : ℝ) c := by
  have hH : (0 : ℝ) < M.H := by exact_mod_cast M.H_pos
  obtain ⟨c, hc, hmin⟩ := Int.exists_least_of_bdd (P := fun v : ℤ => (M.H : ℝ) ≤ M.N v y)
    ⟨M.vlo, fun v hv => by
      by_contra h
      push Not at h
      have := M.N_low (x := y) h
      linarith⟩ ⟨M.vhi, hhi⟩
  have hclo : M.vlo ≤ c := by
    by_contra h
    push Not at h
    have := M.N_low (x := y) h
    linarith
  exact ⟨c, hclo, hmin M.vhi hhi, hc, fun v hv => by
    by_contra h
    push Not at h
    exact absurd (hmin v h) (not_le.mpr hv)⟩

/-- The explicit bound: `Σ_{v ∈ [vlo-1, vhi]} (σ_v + (|H| + ν_v) C)` with `σ_v = Σ_i (|wa_i| + |wb_i| R) |s_i v|`,
`ν_v = Σ_i (|wa_i| + |wb_i| R) n_i v` and `C = |vlo| + |vhi| + 1`. -/
noncomputable def bdd (R : ℝ) : ℝ :=
  ∑ v ∈ Finset.Icc (M.vlo - 1) M.vhi,
    ((∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * |(M.s i v : ℝ)|) +
      (|(M.H : ℝ)| + ∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * (M.n i v : ℝ)) *
        ((|(M.vlo : ℝ)| + |(M.vhi : ℝ)|) + 1))

/-- **The cell ladder is bounded** at every `y` with `|y| ≤ R` where the weights are nonnegative. -/
theorem phi_bdd_at {y R : ℝ} (hy : |y| ≤ R) {c : ℤ} (hlo : M.vlo ≤ c) (hhi : c ≤ M.vhi) :
    |ladF (fun v => M.N v y) (fun v => M.S v y) (M.H : ℝ) c| ≤ M.bdd R := by
  have hR : ∀ i, |(M.wa i : ℝ) + M.wb i * y| ≤ |(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R := fun i => by
    calc |(M.wa i : ℝ) + M.wb i * y| ≤ |(M.wa i : ℝ)| + |(M.wb i : ℝ) * y| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have hSb : ∀ v, |M.S v y| ≤ ∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * |(M.s i v : ℝ)| := fun v => by
    unfold S
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hR i) (abs_nonneg _)
  have hNb : ∀ v, |M.N v y| ≤ ∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * (M.n i v : ℝ) := fun v => by
    unfold N
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M.n i v : ℝ))]
    exact mul_le_mul_of_nonneg_right (hR i) (by positivity)
  have hcC : |(c : ℝ)| ≤ (|(M.vlo : ℝ)| + |(M.vhi : ℝ)|) + 1 := by
    have h1 : (M.vlo : ℝ) ≤ c := by exact_mod_cast hlo
    have h2 : (c : ℝ) ≤ M.vhi := by exact_mod_cast hhi
    rw [abs_le]; constructor <;> nlinarith [neg_abs_le (M.vlo : ℝ), le_abs_self (M.vhi : ℝ),
      abs_nonneg (M.vlo : ℝ), abs_nonneg (M.vhi : ℝ), neg_abs_le (M.vhi : ℝ), le_abs_self (M.vlo : ℝ)]
  have hmem : c - 1 ∈ Finset.Icc (M.vlo - 1) M.vhi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  unfold ladF
  have hterm : |M.S (c - 1) y + ((M.H : ℝ) - M.N (c - 1) y) * (c : ℝ)| ≤
      (∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * |(M.s i (c - 1) : ℝ)|) +
        (|(M.H : ℝ)| + ∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * (M.n i (c - 1) : ℝ)) *
          ((|(M.vlo : ℝ)| + |(M.vhi : ℝ)|) + 1) := by
    refine (abs_add_le _ _).trans (add_le_add (hSb _) ?_)
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (hNb _))) hcC (abs_nonneg _) (by
      have := hNb (c - 1)
      have h0 : 0 ≤ ∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * (M.n i (c - 1) : ℝ) :=
        (abs_nonneg _).trans this
      positivity)
  refine hterm.trans ?_
  unfold bdd
  refine Finset.single_le_sum (f := fun v => ((∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * |(M.s i v : ℝ)|) +
      (|(M.H : ℝ)| + ∑ i, (|(M.wa i : ℝ)| + |(M.wb i : ℝ)| * R) * (M.n i v : ℝ)) *
        ((|(M.vlo : ℝ)| + |(M.vhi : ℝ)|) + 1))) (fun v _ => ?_) hmem
  have hR0 : 0 ≤ R := (abs_nonneg y).trans hy
  positivity

end CellModel

end CatalanCore.Uniform.Content.Generic.UR
