module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CoreUniform
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CompactScalars
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UpperMargin
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Family
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator Classical

/-- The opened matching core converges uniformly on upper compact subsets, including approach to the real face. -/
theorem CurveData.upper_core_limit {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} {δ : ℝ} (X : CurveData C D) (hD : D.Adapted C δ)
    {U : Set ℂ} (hUX : U ⊆ X.domain) (hHpos : ∀ z ∈ U, 0 < (X.H z).re)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ o : Offset P, ∀ z ∈ K, 0 < z.im →
      ‖matchingCore (offset P o) (Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩)
        (gapPhase C j) (decide (z ∈ D.rowLeft)) (P.n0*j : ℝ) (phaseRoot X.H z)
        (rowCoefficient (offset P o) X.H rootCoefficient z) (Beta.z₂ z) (Beta.sq z) -
        X.limitingModel (gapPhase C j) 0 o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε := by
  obtain ⟨c, hc, hmargin⟩ := X.unopened_root_margin hD hUX hHpos K hK hKU
  have hKm : ∀ z ∈ K, z ≠ -1 := by
    intro z hz he
    exact (hKU hz).2 (by simp [he, marked])
  have hKX : K ⊆ X.U := fun z hz => X.domain_subset (hUX (hKU hz).1)
  have heach : ∀ o : Offset P, ∀ᶠ j : ℕ in atTop, ∀ z ∈ K, 0 < z.im →
      ‖matchingCore (offset P o) (Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩)
        (gapPhase C j) (decide (z ∈ D.rowLeft)) (P.n0*j : ℝ) (phaseRoot X.H z)
        (rowCoefficient (offset P o) X.H rootCoefficient z) (Beta.z₂ z) (Beta.sq z) -
        X.limitingModel (gapPhase C j) 0 o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε := by
    intro o
    obtain ⟨B, hB, hb⟩ := X.compact_scalar_bounds (offset P o) K hK hKX hKm
    let α := {z : ℂ // z ∈ K ∧ 0 < z.im}
    have hn0 : 0 < (P.n0 : ℝ) := by exact_mod_cast hP.1
    have hh := matchingCore_uniform (fun _ : α => offset P o)
      (fun j _ => Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩)
      (fun j _ => gapPhase C j) (fun j => ((P.n0*j : ℝ) : ℂ))
      (fun z : α => phaseRoot X.H z) (fun z : α => rowCoefficient (offset P o) X.H rootCoefficient z)
      (fun z : α => Beta.z₂ z) (fun z : α => Beta.sq z) (fun z : α => decide ((z : ℂ) ∈ D.rowLeft))
      (mul_pos hn0 hc) hB (fun j hj => size_ne_zero hP hj)
      (fun z => phaseRoot_ne_zero (X.coefficient_ne z (hKX z.property.1)) z.property.2.ne')
      (fun j _ => by simp [Solves.sign]) (fun j _ => gapPhase_norm C j)
      (fun z => ⟨(hb z z.property.1).1, (hb z z.property.1).2.1, (hb z z.property.1).2.2.1,
        (hb z z.property.1).2.2.2.1, (hb z z.property.1).2.2.2.2.1, (hb z z.property.1).2.2.2.2.2.2.1⟩)
      (by
        intro j hj z hopen
        have hno : (z : ℂ) ∉ D.rowLeft := by simpa using hopen
        have hm := mul_le_mul_of_nonneg_left (hmargin z z.property.1 z.property.2 hno)
          (show (0 : ℝ) ≤ P.n0*j by positivity)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith)
      ε hε
    filter_upwards [hh] with j hj
    intro z hz him
    have hh' := hj (⟨z, hz, him⟩ : α)
    simpa only [CurveData.limitingModel, physicalModel, show decide (0 ≤ z.im) = true by simp [him.le]] using hh'
  simpa only [Filter.eventually_all] using heach

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

