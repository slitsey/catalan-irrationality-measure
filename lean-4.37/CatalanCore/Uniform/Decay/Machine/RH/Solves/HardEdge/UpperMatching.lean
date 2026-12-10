module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RemainderUniform
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UpperCoreLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator Classical

/-- The exact upper factorization and the two uniform limits give physical matching. -/
theorem CurveData.upper_matching {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} {δ : ℝ} (X : CurveData C D) (hD : D.Adapted C δ)
    {U : Set ℂ} (hUX : U ⊆ X.domain) (hHpos : ∀ z ∈ U, 0 < (X.H z).re)
    {c : ℝ} (hc : 0 < c) (hphase : ∀ z ∈ U, 0 ≤ z.im → c ≤ C.lensPhase z)
    (hfactor : ∀ z ∈ U, 0 < z.im → ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P,
      X.actualFrame j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹ =
      matchingCore (offset P o) (Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩)
        (gapPhase C j) (decide (z ∈ D.rowLeft)) (P.n0*j : ℝ) (phaseRoot X.H z)
        (rowCoefficient (offset P o) X.H rootCoefficient z) (Beta.z₂ z) (Beta.sq z) *
        (1 + upperRemainder C D j t o z))
    (hrow : ∀ z ∈ U, 0 < z.im → ∀ j : ℕ, ∀ t : ℂ, ∀ o : Offset P,
      ‖rowRemainder C D j t o z‖ ≤ ‖uncoupling C j o z‖ *
        (‖phaseRoot X.H z‖ * ‖Beta.z₂ z ^ (offset P o).g‖ *
          ‖rowCoefficient (offset P o) X.H rootCoefficient z‖⁻¹ / 2))
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t k : ℂ, ∀ o : Offset P, ∀ z ∈ K, 0 < z.im →
      ‖X.actualFrame j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹ -
        X.limitingModel (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε := by
  have hKX : K ⊆ X.U \ marked C := fun z hz => ⟨X.domain_subset (hUX (hKU hz).1), (hKU hz).2⟩
  obtain ⟨B, hB, hb⟩ := X.model_uniform_bound K hK hKX
  let α := (ℂ × ℂ) × Offset P × {z : ℂ // z ∈ K ∧ 0 < z.im}
  let A : ℕ → α → Mat := fun j a => matchingCore (offset P a.2.1)
    (Solves.sign P a.2.1 ⟨j % 2, Nat.mod_lt j (by norm_num)⟩) (gapPhase C j)
    (decide ((a.2.2 : ℂ) ∈ D.rowLeft)) (P.n0*j : ℝ) (phaseRoot X.H a.2.2)
    (rowCoefficient (offset P a.2.1) X.H rootCoefficient a.2.2) (Beta.z₂ a.2.2) (Beta.sq a.2.2)
  let M : ℕ → α → Mat := fun j a => X.limitingModel (gapPhase C j) 0 a.2.1
    ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ a.2.2
  let R : ℕ → α → Mat := fun j a => upperRemainder C D j a.1.1 a.2.1 a.2.2
  have hM : ∀ j a, ‖M j a‖ ≤ B := by
    intro j a
    exact (hb (gapPhase C j) (gapPhase_norm C j) a.2.1 _ a.2.2 a.2.2.property.1 a.2.2.property.2.ne').1
  have hA : ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ a, ‖A j a - M j a‖ ≤ η := by
    intro η hη
    filter_upwards [X.upper_core_limit hP hD hUX hHpos K hK hKU η hη] with j hj
    intro a
    exact hj a.2.1 a.2.2 a.2.2.property.1 a.2.2.property.2
  have hR : ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ a, ‖R j a‖ ≤ η := by
    intro η hη
    filter_upwards [X.upper_remainder_limit hP (fun z hz => X.domain_subset (hUX hz)) hc hphase hrow K hK hKU η hη] with j hj
    intro a
    exact hj a.1.1 a.2.1 a.2.2 a.2.2.property.1 a.2.2.property.2
  filter_upwards [uniform_mul_one_add A M R hB.le hM hA hR ε hε] with j hj
  intro t k o z hz him
  rw [hfactor z (hKU hz).1 him j t k o]
  exact hj ((t,k),o,⟨z,hz,him⟩)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
