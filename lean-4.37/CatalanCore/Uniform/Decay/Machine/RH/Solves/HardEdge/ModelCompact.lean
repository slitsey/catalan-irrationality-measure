module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CompactScalars
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelBoundsPoint

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- Compact bounds hold simultaneously for every unit phase and both nonreal faces. -/
theorem CurveData.compact_model_bound {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ X.U) (hKm : ∀ z ∈ K, z ≠ -1) :
    ∃ B > (0 : ℝ), ∀ sign κ : ℂ, ‖sign‖ = 1 → ‖κ‖ = 1 → ∀ z ∈ K, z.im ≠ 0 →
      ‖physicalModel p sign κ X.H z‖ ≤ B ∧ ‖(physicalModel p sign κ X.H z)⁻¹‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := X.compact_scalar_bounds p K hK hKU hKm
  refine ⟨4 * B ^ 2, by nlinarith, ?_⟩
  intro sign κ hsign hκ z hz him
  have hsc := hb z hz
  have hz0 : z ≠ 0 := by intro he; have hh := X.negative_re z (hKU hz); simpa [he] using hh
  have hz1 : z ≠ 1 := by intro he; have hh := X.negative_re z (hKU hz); norm_num [he] at hh
  have hd := (rowCoefficient_germ p (X.analytic z (hKU hz)).2.1
    (rootCoefficient_analyticAt_left (X.negative_re z (hKU hz))) hz0 hz1
    (X.coefficient_ne z (hKU hz)) (rootCoefficient_ne_of_ne_one hz1)).2
  exact modelFrame_bounds_point p hsign hκ (phaseRoot_ne_zero (X.coefficient_ne z (hKU hz)) him)
    hd (Beta.z₂_ne_zero z) (Beta.sq_ne_zero_offReal him) hB hsc.1 hsc.2.1
    hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2.1 hsc.2.2.2.2.2.1 hsc.2.2.2.2.2.2.1 hsc.2.2.2.2.2.2.2 _

/-- Finitely many offsets have one compact bound for the model and its inverse. -/
theorem CurveData.model_uniform_bound {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ X.U \ marked C) :
    ∃ B > (0 : ℝ), ∀ κ : ℂ, ‖κ‖ = 1 → ∀ o parity z, z ∈ K → z.im ≠ 0 →
      ‖physicalModel (offset P o) (sign P o parity) κ X.H z‖ ≤ B ∧
      ‖(physicalModel (offset P o) (sign P o parity) κ X.H z)⁻¹‖ ≤ B := by
  have hKm : ∀ z ∈ K, z ≠ -1 := by
    intro z hz he
    exact (hKU hz).2 (by simp [he, marked])
  choose B hB hb using fun o : Offset P => X.compact_model_bound (offset P o) K hK
    (fun z hz => (hKU hz).1) hKm
  let A := (∑ o : Offset P, B o) + 1
  have hsum : 0 ≤ ∑ o : Offset P, B o := Finset.sum_nonneg fun o _ => (hB o).le
  refine ⟨A, by dsimp [A]; linarith, ?_⟩
  intro κ hκ o parity z hz him
  have hBo : B o ≤ A := by
    have hh := Finset.single_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Offset P))) => (hB a).le) (Finset.mem_univ o)
    dsimp [A]
    linarith
  have hs : ‖sign P o parity‖ = 1 := by simp [sign, norm_zpow]
  exact ⟨((hb o (sign P o parity) κ hs hκ z hz him).1).trans hBo,
    ((hb o (sign P o parity) κ hs hκ z hz him).2).trans hBo⟩

#print axioms CurveData.model_uniform_bound

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
