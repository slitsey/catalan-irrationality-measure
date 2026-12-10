module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Controls
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Physical

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

noncomputable def rowPhase {P : Parameters} (C : Curve P) (j : ℕ) : Fin 2 → ℂ := ![1, freePhase C j]

theorem rowPhase_norm {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 2) : ‖rowPhase C j a‖ = 1 := by
  fin_cases a
  · exact norm_one
  · exact freePhase_norm C j

theorem inverseDensity_transform {P : Parameters} (C : Curve P) (j : ℕ)
    (p : Beta.Tuple) (a : Fin 4) (e r : ℤ) {z : ℂ} (hz : z ≠ 0)
    (hs : Beta.sq z = z * inverseRoot z⁻¹) :
    z⁻¹ ^ 2 * inverseDensity C j p a e r z⁻¹ =
      normalizedExponential C j a z * z ^ r * rowKernel p e z := by
  have hc := inverseCore_eq p e r (inv_ne_zero hz) (by simpa only [inv_inv] using hs)
  simp only [inv_inv] at hc
  rw [inverseDensity, inverseGauge_eq C j a (inv_ne_zero hz)]
  simp only [inv_inv]
  linear_combination hc * normalizedExponential C j a z

theorem rowDegree_normalized (P : Parameters) (j : ℕ) (o : Offset P) (a : Fin 2) :
    rowDegree (Beta.tuple P j o) a - nominalPower P j (a.castLE (by decide)) =
      (![((offset P o).n : ℤ), 1] : Fin 2 → ℤ) a := by
  fin_cases a
  · change ((Beta.tuple P j o).n : ℤ) - ((P.n0 * j : ℕ) : ℤ) * 1 = ((offset P o).n : ℤ)
    rw [StepsProof.tuple_add_offset]
    simp [StepsProof.addTuple, Beta.nominal, Parameters.n, offset]
  · norm_num [rowDegree, nominalPower, sheetPower]

theorem density_physical_relation {P : Parameters} {C : Curve P} (A : DensityData C)
    (j : ℕ) (o : Offset P) (a : Fin 2) {z : ℂ} (hz : z ≠ 0) (hw : ‖z⁻¹‖ ≤ A.S) :
    rowPhase C j a * z⁻¹ ^ 2 * chartDensity C j o a z⁻¹ =
      physicalDiagonal C j ((offset P o).n : ℤ) z (a.castLE (by decide)) *
        rowKernel (Beta.tuple P j o) (rowExponent (Beta.tuple P j o) a) z := by
  have hRoot := (A.root z⁻¹ hw).2.2.2.2.2.2 (inv_ne_zero hz)
  simp only [inv_inv] at hRoot
  have hc := inverseDensity_transform C j (Beta.tuple P j o) (a.castLE (by decide))
    (rowExponent (Beta.tuple P j o) a) (rowDegree (Beta.tuple P j o) a) hz hRoot
  change rowPhase C j a * z⁻¹ ^ 2 * inverseDensity C j _ _ _ _ z⁻¹ = _
  rw [mul_assoc, hc]
  have hpow : rowPhase C j a * normalizedExponential C j (a.castLE (by decide)) z *
      z ^ rowDegree (Beta.tuple P j o) a = physicalDiagonal C j ((offset P o).n : ℤ) z (a.castLE (by decide)) := by
    unfold normalizedExponential
    calc
      _ = exponential C j (a.castLE (by decide)) z * rowPhase C j a *
          z ^ (rowDegree (Beta.tuple P j o) a - nominalPower P j (a.castLE (by decide))) := by
        rw [sub_eq_add_neg, zpow_add₀ hz]
        ring
      _ = _ := by
        rw [rowDegree_normalized P j o a]
        fin_cases a <;> simp [physicalDiagonal, rowPhase]
  linear_combination hpow * rowKernel (Beta.tuple P j o) (rowExponent (Beta.tuple P j o) a) z

#print axioms density_physical_relation

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
