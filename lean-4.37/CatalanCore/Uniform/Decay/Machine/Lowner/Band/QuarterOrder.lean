module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterRoots
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem quarterRoot_order (r J : ℝ) :
    analyticOrderAt (quarterRoot r J) 0 = if r = J then 1 else 0 := by
  classical
  by_cases hr : r = J
  · have hf : quarterRoot r J = id := by funext u; simp [quarterRoot,hr]
    rw [hf,analyticOrderAt_id,if_pos hr]
  · rw [if_neg hr]
    exact (quarterRoot_analytic r J).analyticOrderAt_eq_zero.mpr (quarterRoot_nonzero_at_zero hr)

theorem quarterRoots_order (rs : List ℝ) (J : ℝ) :
    analyticOrderAt (quarterRoots rs J) 0 = (rs.count J : ℕ∞) := by
  classical
  induction rs with
  | nil =>
    change analyticOrderAt (fun _ : ℂ => (1 : ℂ)) 0 = 0
    exact analyticOrderAt_eq_zero.mpr (.inr one_ne_zero)
  | cons r rs ih =>
    change analyticOrderAt (quarterRoot r J * quarterRoots rs J) 0 = _
    rw [analyticOrderAt_mul (quarterRoot_analytic r J) (quarterRoots_analytic rs J),quarterRoot_order,ih]
    by_cases hr : r = J
    · subst r; simp [List.count_cons,add_comm]
    · simp [hr,Ne.symm hr,List.count_cons,add_comm]

noncomputable def quarterMultiplier (d : Data) (j : ℝ) (u : ℂ) : ℂ :=
  (Real.sqrt d.A : ℂ)*CoverAux.eval d.H ((d.realProjection j : ℂ)+u^2)*
    tipRoot d.η (quarterLift d j u)

theorem quarterMultiplier_analytic (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) :
    AnalyticAt ℂ (quarterMultiplier d j) 0 := by
  have hz : AnalyticAt ℂ (fun u : ℂ => (d.realProjection j : ℂ)+u^2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  have hH : AnalyticAt ℂ (fun z => CoverAux.eval d.H z) ((d.realProjection j : ℂ)+(0 : ℂ)^2) :=
    (Polynomial.differentiable (d.H.map (algebraMap ℝ ℂ))).analyticAt _
  have ht : AnalyticAt ℂ (fun u => tipRoot d.η (quarterLift d j u)) 0 := by
    have ha : AnalyticAt ℂ (tipRoot d.η) (quarterLift d j 0) := by
      simpa only [quarterLift_zero d h j] using tipRoot_analytic_real d.η hj
    exact ha.comp (quarterLift_analytic d h j)
  exact (analyticAt_const.mul (AnalyticAt.comp (f := fun u : ℂ => (d.realProjection j : ℂ)+u^2) hH hz)).mul ht

theorem quarterMultiplier_nonzero (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0) : quarterMultiplier d j 0 ≠ 0 := by
  have ht : tipRoot d.η (j : ℂ) ≠ 0 := by
    intro hh
    have hs := tipRoot_at_real_square d hj
    rw [hh,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    exact Q_at_real_ne_zero d h j hs.symm
  have hA : (Real.sqrt d.A : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr h.A_pos)
  simpa only [quarterMultiplier,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,quarterLift_zero d h j] using
    mul_ne_zero (mul_ne_zero hA hH) ht

theorem quarterY_order (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0) :
    analyticOrderAt (quarterY d j) 0 = (d.roots.count (d.realProjection j) : ℕ∞) := by
  change analyticOrderAt (quarterMultiplier d j * quarterRoots d.roots (d.realProjection j)) 0 = _
  rw [analyticOrderAt_mul (quarterMultiplier_analytic d h hj) (quarterRoots_analytic _ _),
    (quarterMultiplier_analytic d h hj).analyticOrderAt_eq_zero.mpr (quarterMultiplier_nonzero d h hj hH),
    zero_add,quarterRoots_order]

theorem quarterY_simple (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection j) = 1) :
    quarterY d j 0 = 0 ∧ deriv (quarterY d j) 0 ≠ 0 := by
  have ha := quarterY_analytic d h hj
  have ho : analyticOrderAt (quarterY d j) 0 = 1 := by rw [quarterY_order d h hj hH,hc]; rfl
  have hz : quarterY d j 0 = 0 := ha.analyticOrderAt_ne_zero.mp (by rw [ho]; norm_num)
  refine ⟨hz,ha.deriv.analyticOrderAt_eq_zero.mp ?_⟩
  exact analyticOrderAt_deriv_of_pos ha (n := 0) (by simpa using ho)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
