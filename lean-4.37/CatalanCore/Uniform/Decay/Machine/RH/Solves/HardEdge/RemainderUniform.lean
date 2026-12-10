module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Remainder
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CompactScalars

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The complete triangular remainder tends uniformly to zero on upper compact subsets. -/
theorem CurveData.upper_remainder_limit {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) {U : Set ℂ} (hUX : U ⊆ X.U)
    {c : ℝ} (hc : 0 < c) (hphase : ∀ z ∈ U, 0 ≤ z.im → c ≤ C.lensPhase z)
    (hrow : ∀ z ∈ U, 0 < z.im → ∀ j : ℕ, ∀ t : ℂ, ∀ o : Offset P,
      ‖rowRemainder C D j t o z‖ ≤ ‖uncoupling C j o z‖ *
        (‖phaseRoot X.H z‖ * ‖Beta.z₂ z ^ (offset P o).g‖ *
          ‖rowCoefficient (offset P o) X.H rootCoefficient z‖⁻¹ / 2))
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ∀ o : Offset P, ∀ z ∈ K, 0 < z.im →
      ‖upperRemainder C D j t o z‖ ≤ ε := by
  let Kp := K ∩ {z : ℂ | 0 ≤ z.im}
  have hKp : IsCompact Kp := hK.inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨A, hA, ha⟩ := uncoupling_bound hP C hKp (fun _ hz => hz.2) hc
    (fun z hz => hphase z (hKU hz.1).1 hz.2)
  have hn0 : 0 < (P.n0 : ℝ) := by exact_mod_cast hP.1
  have hKm : ∀ z ∈ K, z ≠ -1 := by
    intro z hz he
    exact (hKU hz).2 (by simp [he, marked])
  have hKX : K ⊆ X.U := fun z hz => hUX (hKU hz).1
  have heach : ∀ o : Offset P, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ∀ z ∈ K, 0 < z.im →
      ‖upperRemainder C D j t o z‖ ≤ ε := by
    intro o
    obtain ⟨B, hB, hb⟩ := X.compact_scalar_bounds (offset P o) K hK hKX hKm
    have hB0 : 0 ≤ B := by linarith
    have ht : Tendsto (fun j : ℕ => (P.n0*c) * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hn0 hc)
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    have hlim : Tendsto (fun j : ℕ => (4*A*(1+B^3/2)) * Real.exp (-(P.n0*c)*j)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, mul_zero] using he.const_mul (4*A*(1+B^3/2))
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
    intro t z hz him
    have hα := ha j o z ⟨hz, him.le⟩
    have hβ := hrow z (hKU hz).1 him j t o
    have hsc := hb z hz
    have hcoeff : ‖phaseRoot X.H z‖ * ‖Beta.z₂ z ^ (offset P o).g‖ *
        ‖rowCoefficient (offset P o) X.H rootCoefficient z‖⁻¹ / 2 ≤ B^3/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc
        _ ≤ (B * B) * B := mul_le_mul
          (mul_le_mul hsc.2.2.1 hsc.1 (norm_nonneg _) hB0) hsc.2.2.2.2.2.1
          (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hB0 hB0)
        _ = _ := by ring
    have hrow' : ‖rowRemainder C D j t o z‖ ≤ (A * Real.exp (-(P.n0*c)*j)) * (B^3/2) :=
      hβ.trans (mul_le_mul hα hcoeff (by positivity) (by positivity))
    rw [upperRemainder_formula C D j t o him]
    calc
      _ ≤ 4 * (‖uncoupling C j o z‖ + ‖rowRemainder C D j t o z‖) := triangular_remainder_norm _ _
      _ ≤ 4 * (A * Real.exp (-(P.n0*c)*j) + (A * Real.exp (-(P.n0*c)*j)) * (B^3/2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hα hrow') (by norm_num)
      _ = (4*A*(1+B^3/2)) * Real.exp (-(P.n0*c)*j) := by ring
      _ ≤ ε := hj.le
  have hall : ∀ᶠ j : ℕ in atTop, ∀ o : Offset P, ∀ t : ℂ, ∀ z ∈ K, 0 < z.im →
      ‖upperRemainder C D j t o z‖ ≤ ε := by simpa only [Filter.eventually_all] using heach
  filter_upwards [hall] with j hj
  intro t o z hz him
  exact hj o t z hz him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

