module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.AnalyticFactors
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def columnGermExponent {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (z : ℂ) : ℝ :=
  (P.n0 : ℝ)*(X.lowerG 2 z-X.upperG 3 z).re+Real.log ‖Seams.columnProduct (Beta.nominal P 1) z‖

theorem columnProduct_analytic_ne (p : Beta.Tuple) {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (Seams.columnProduct p) z ∧ Seams.columnProduct p z ≠ 0 := by
  exact ⟨(analyticAt_id.zpow hz).mul ((analyticAt_const.sub analyticAt_id).zpow (sub_ne_zero.mpr (Ne.symm h1))),
    mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1)))⟩

theorem columnGermExponent_continuousAt {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) {z : ℂ} (hz : z ∈ X.domain) : ContinuousAt (columnGermExponent X) z := by
  have hz0 : z ≠ 0 := fun h => X.ordinary hz (by simp [marked,h])
  have hz1 : z ≠ 1 := fun h => X.ordinary hz (by simp [marked,h])
  have hc := columnProduct_analytic_ne (Beta.nominal P 1) hz0 hz1
  unfold columnGermExponent
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    ((X.lower_analytic 2 z hz).sub (X.upper_analytic 3 z hz)).continuousAt)).add
      (hc.1.continuousAt.norm.log (norm_ne_zero_iff.mpr hc.2))

theorem columnGermExponent_centre {P : Parameters} (hP : Admissible P) {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (hx0 : 0 < x) (hx1 : x < 1) : columnGermExponent X x = (P.n0 : ℝ)*C.colPhase x := by
  have hz0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have hn := Seams.normalized_column_norm hP C 1 hx0 hx1
  have hp := (columnProduct_analytic_ne (Beta.nominal P 1) hz0 hz1).2
  have hl := congrArg Real.log hn
  rw [norm_mul,Complex.norm_exp,Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hp),Real.log_exp,Real.log_exp] at hl
  unfold columnGermExponent
  rw [X.lower_value 2,X.upper_value 3]
  simpa only [Nat.cast_one,mul_one,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hl

theorem column_germ_bound {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) {K : Set ℂ} (hK : IsCompact K) (hKX : K ⊆ X.domain)
    (hneg : ∀ z ∈ K, columnGermExponent X z < 0) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ z ∈ K,
      ‖Complex.exp ((P.n0*j : ℝ)*(X.lowerG 2 z-X.upperG 3 z))*Seams.columnProduct (Beta.tuple P j o) z‖ ≤ A*Real.exp (-c*j) := by
  have hz0 (z : ℂ) (hz : z ∈ K) : z ≠ 0 := fun h => X.ordinary (hKX hz) (by simp [marked,h])
  have hz1 (z : ℂ) (hz : z ∈ K) : z ≠ 1 := fun h => X.ordinary (hKX hz) (by simp [marked,h])
  obtain ⟨c,hc,A,hA,hbound⟩ := compact_exp_power_bound hK (P.n0 : ℝ)
    (fun z => X.lowerG 2 z-X.upperG 3 z) (Seams.columnProduct (Beta.nominal P 1)) (offsetColumn P)
    (fun z hz => ((X.lower_analytic 2 z (hKX hz)).sub (X.upper_analytic 3 z (hKX hz))).continuousAt.continuousWithinAt)
    (fun z hz => (columnProduct_analytic_ne _ (hz0 z hz) (hz1 z hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => (columnProduct_analytic_ne _ (hz0 z hz) (hz1 z hz)).2)
    (fun o z hz => (Weights.offsetColumn_analytic_ne P o (hz0 z hz) (hz1 z hz)).1.continuousAt.continuousWithinAt) hneg
  refine ⟨c,hc,A,hA,?_⟩
  intro j o z hz
  rw [Seams.columnProduct_tuple P j o (hz0 z hz) (sub_ne_zero.mpr (Ne.symm (hz1 z hz))),
    Seams.columnProduct_nominal,← mul_assoc]
  exact hbound j o z hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
