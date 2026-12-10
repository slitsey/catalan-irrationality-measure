module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Primitive
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Cubic

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

def localPhase (b : ℂ → ℂ) (e z : ℂ) : ℂ :=
  (z - e) ^ (3 / 2 : ℂ) * primitiveCoefficient b e z

theorem localPhase_center (b : ℂ → ℂ) (e : ℂ) : localPhase b e e = 0 := by
  norm_num [localPhase]

theorem localPhase_continuousAt {b : ℂ → ℂ} {e : ℂ} (hb : AnalyticAt ℂ b e) :
    ContinuousAt (localPhase b e) e := by
  have hp : ContinuousAt (fun z : ℂ => (z - e) ^ (3 / 2 : ℂ)) e := by
    have hs : ContinuousAt (fun z : ℂ => z - e) e := continuousAt_id.sub continuousAt_const
    simpa only [Function.comp_def] using (Complex.continuousAt_cpow_const_of_re_pos (z := e - e)
      (by simp : 0 ≤ (e - e).re ∨ (e - e).im ≠ 0)
      (by norm_num : 0 < (3 / 2 : ℂ).re)).comp (f := fun z : ℂ => z - e) hs
  exact hp.mul (primitiveCoefficient_analyticAt hb).continuousAt

theorem localPhase_hasDerivAt {b : ℂ → ℂ} {e z : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r)
    (hs : z - e ∈ Complex.slitPlane) :
    HasDerivAt (localPhase b e) (2 * b z * (z - e) ^ (1 / 2 : ℂ)) z := by
  have hd := (((hasDerivAt_id z).sub_const e).cpow_const (c := (3 / 2 : ℂ)) hs).mul
    (primitiveCoefficient_hasDerivAt hb hz)
  have he := primitiveCoefficient_euler hb hz
  rw [(primitiveCoefficient_hasDerivAt hb hz).deriv] at he
  have hp : (z - e) ^ (3 / 2 : ℂ) = (z - e) * (z - e) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num,
      Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hs), Complex.cpow_one]
  have hval : (3 / 2 : ℂ) * (z - e) ^ ((3 / 2 : ℂ) - 1) * 1 * primitiveCoefficient b e z +
      (z - e) ^ (3 / 2 : ℂ) *
        (∫ t in Ioc (0 : ℝ) 1, primitiveKernelDeriv b e z t) =
      2 * b z * (z - e) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num, hp]
    linear_combination ((z - e) ^ (1 / 2 : ℂ)) * he
  unfold localPhase
  simpa only [Pi.mul_def, id_eq] using hd.congr_deriv hval

theorem localPhase_sq (b : ℂ → ℂ) (e z : ℂ) :
    localPhase b e z ^ 2 = (z - e) ^ 3 * primitiveCoefficient b e z ^ 2 := by
  rw [localPhase, mul_pow, ← Complex.cpow_mul_nat]
  norm_num

theorem exists_localPhase_cubic_coordinate {b : ℂ → ℂ} {e : ℂ}
    (hb : AnalyticAt ℂ b e) (hb0 : b e ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 e, (4 / 9 : ℂ) * f z ^ 3 = localPhase b e z ^ 2 := by
  obtain ⟨f, hf, hfe, hdf, heq⟩ := analytic_cubic_coordinate
    (primitiveCoefficient_analyticAt hb) (primitiveCoefficient_ne hb0)
  refine ⟨f, hf, hfe, hdf, ?_⟩
  filter_upwards [heq] with z hz
  simpa only [localPhase_sq] using hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
