module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootOrders
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootContinuation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

noncomputable def bandRoot (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.I * (-1 - z) ^ (1 / 2 : ℂ) * H z / 4

theorem phaseRoot_upper (H : ℂ → ℂ) {z : ℂ} (hz : 0 < z.im) :
    phaseRoot H z = bandRoot H z := by
  have hh := Beta.sqrt_neg_of_im_pos (z := z + 1) (by simpa using hz)
  simp only [Complex.sqrt, ← one_div] at hh
  rw [show -(z + 1) = -1 - z by ring] at hh
  dsimp [phaseRoot, bandRoot]
  rw [hh]
  simp only [mul_assoc, mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_mul] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem phaseRoot_lower (H : ℂ → ℂ) {z : ℂ} (hz : z.im < 0) :
    phaseRoot H z = -bandRoot H z := by
  have hh := Beta.sqrt_neg_of_im_neg (z := z + 1) (by simpa using hz)
  simp only [Complex.sqrt, ← one_div] at hh
  rw [show -(z + 1) = -1 - z by ring] at hh
  dsimp [phaseRoot, bandRoot]
  rw [hh]
  simp only [mul_assoc, Complex.I_mul_I, neg_mul, one_mul, neg_div, neg_neg] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The principal root has a single analytic upper germ on either side of minus one. -/
theorem phaseRoot_germ {H : ℂ → ℂ} {x : ℝ} (hx : x ≠ -1)
    (hH : AnalyticAt ℂ H (x : ℂ)) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ),
        (0 < z.im → phaseRoot H z = W z) ∧
        (z.im < 0 → phaseRoot H z = if x < -1 then -W z else W z) := by
  by_cases hleft : x < -1
  · have hr : AnalyticAt ℂ (fun z : ℂ => (-1 - z) ^ (1 / 2 : ℂ)) (x : ℂ) := by
      have hs : (-1 - (x : ℂ)) ∈ Complex.slitPlane := by
        apply Complex.mem_slitPlane_iff.mpr
        left
        simpa using (show 0 < -1 - x by linarith)
      have hh := Beta.analyticAt_sqrt_comp (x := (x : ℂ)) (f := fun z : ℂ => -1 - z) (analyticAt_const.fun_sub analyticAt_id) hs
      simpa only [Complex.sqrt, ← one_div, Pi.sub_def, Pi.add_def, id_eq] using hh
    refine ⟨bandRoot H, ((analyticAt_const.fun_mul hr).fun_mul hH).div_const, ?_⟩
    exact Filter.Eventually.of_forall fun z => ⟨phaseRoot_upper H, fun hz => by
      simpa only [if_pos hleft] using phaseRoot_lower H hz⟩
  · have hxpos : -1 < x := lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hx)
    have hr : AnalyticAt ℂ (fun z : ℂ => (z + 1) ^ (1 / 2 : ℂ)) (x : ℂ) := by
      have hs : ((x : ℂ) + 1) ∈ Complex.slitPlane := by
        apply Complex.mem_slitPlane_iff.mpr
        left
        simpa using (show 0 < x + 1 by linarith)
      have hh := Beta.analyticAt_sqrt_comp (x := (x : ℂ)) (f := fun z : ℂ => z + 1) (analyticAt_id.fun_add analyticAt_const) hs
      simpa only [Complex.sqrt, ← one_div, Pi.sub_def, Pi.add_def, id_eq] using hh
    refine ⟨phaseRoot H, (hr.fun_mul hH).div_const, ?_⟩
    exact Filter.Eventually.of_forall fun z => ⟨fun _ => rfl, fun _ => by rw [if_neg hleft]⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


