module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.GluedEnds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.InfinityRow

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- The zero at infinity lowers all four physical model orders by one. -/
theorem modelRow_infty {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (T : Transition X.cover 4)
    (hT : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    {h : Fin X.count → ℂ → Fin 4 → ℂ} (hh : T.IsRow 0 h) :
    ∀ a, ∃ A : ℝ, ∀ᶠ z in cobounded ℂ, z.im ≠ 0 →
      ‖modelRow X κ t o parity h a z‖ ≤
        A * ‖z‖ ^ ((![((offset P o).n : ℤ) - 1, 0, -1, -((offset P o).n : ℤ) - 1] : Fin 4 → ℤ) a) := by
  classical
  intro a
  let i := X.cover.top
  have hlarge : X.large i ∈ cobounded ℂ :=
    mem_of_superset X.cover.top_mem (X.U_subset_large i)
  obtain ⟨H, hH, hnorm⟩ := norm_decay_at_infty X.cover.top_mem (hh.holo i) hh.infty
  let v : ℤ := ((offset P o).n : ℤ)
  let q : ℤ := (![v, 1, 0, -v] : Fin 4 → ℤ) a
  have hentries : ∀ r : Fin 4, ∃ B : ℝ, ∀ᶠ z in cobounded ℂ, z.im ≠ 0 →
      ‖(X.chart i).M κ t o parity z r a‖ ≤ B * ‖z‖ ^ q := by
    intro r
    exact ((X.chart i).model_type κ t hκ ht o parity r).infty hlarge a
  choose B hB using hentries
  have hall : ∀ᶠ z in cobounded ℂ, ∀ r : Fin 4, z.im ≠ 0 →
      ‖(X.chart i).M κ t o parity z r a‖ ≤ B r * ‖z‖ ^ q := by
    rw [Filter.eventually_all]
    exact hB
  have hexp : q - 1 = (![v - 1, 0, -1, -v - 1] : Fin 4 → ℤ) a := by
    fin_cases a <;> simp [q]
  refine ⟨H * ∑ r : Fin 4, |B r|, ?_⟩
  filter_upwards [hall, hnorm, X.cover.top_mem, LimitProof.eventually_ne_cobounded 0] with z hz hznorm hzi hz0
  intro him
  rw [congrFun (modelRow_eq X hκ ht o parity T hT hh i hzi him) a]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hp : ‖z‖⁻¹ * ‖z‖ ^ q = ‖z‖ ^ (q - 1) := by
    rw [zpow_sub₀ hnz, zpow_one]
    ring
  have hq : 0 ≤ ‖z‖ ^ q := zpow_nonneg (norm_nonneg _) _
  have he := row_component_le (h i z) ((X.chart i).M κ t o parity z) a
    (H * ‖z‖⁻¹) (‖z‖ ^ q) (fun r => |B r|)
    (mul_nonneg hH.le (inv_nonneg.mpr (norm_nonneg _))) hznorm
    (fun r => (hz r him).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hq))
  calc
    _ ≤ ((H * ‖z‖⁻¹) * ∑ r : Fin 4, |B r|) * ‖z‖ ^ q := he
    _ = (H * ∑ r : Fin 4, |B r|) * (‖z‖⁻¹ * ‖z‖ ^ q) := by ring
    _ = _ := by rw [hp, hexp]

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
