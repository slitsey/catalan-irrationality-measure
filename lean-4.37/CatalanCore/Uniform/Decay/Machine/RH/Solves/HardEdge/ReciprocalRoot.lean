module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Identify
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

/-- The reciprocal spectral root has an analytic coefficient times the hard-edge inverse square root. -/
theorem reciprocal_root_coefficient :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b (-1) ∧ b (-1) ≠ 0 ∧
      ∀ z : ℂ, 0 < z.im → 2 * b z * (z + 1) ^ (-1 / 2 : ℂ) = 1 / Beta.sq z := by
  let r : ℂ → ℂ := fun z => upperCpow (1 / 2) (z - 1)
  have hr0 : AnalyticAt ℂ (upperCpow (1 / 2)) ((-1 : ℂ) - 1) := by
    convert analyticAt_upperCpow (x := (-2 : ℝ)) (by norm_num) (1 / 2) using 1 <;> norm_num
  have hr : AnalyticAt ℂ r (-1) := hr0.comp (f := fun z : ℂ => z - 1) (x := (-1 : ℂ)) (analyticAt_id.sub analyticAt_const)
  have hre : r (-1) ≠ 0 := by
    intro he
    have hs := upperCpow_half_sq ((-1 : ℂ) - 1)
    change r (-1) ^ 2 = (-1 : ℂ) - 1 at hs
    rw [he] at hs
    norm_num at hs
  let b : ℂ → ℂ := fun z => 1 / (2 * r z)
  have hb : AnalyticAt ℂ b (-1) := analyticAt_const.div (analyticAt_const.mul hr) (mul_ne_zero (by norm_num) hre)
  refine ⟨b, hb, one_div_ne_zero (mul_ne_zero (by norm_num) hre), ?_⟩
  intro z hz
  have hminus : z - 1 ≠ 0 := by intro h; have he := congrArg Complex.im h; simp at he; linarith
  have hplus : z + 1 ≠ 0 := by intro h; have he := congrArg Complex.im h; simp at he; linarith
  have hm : (z - 1) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hminus)
  have hp : (z + 1) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hplus)
  dsimp only [b, r]
  rw [upperCpow_eq (by simpa using hz.le), show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
  dsimp only [Beta.sq]
  field_simp [hm, hp]
  <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge



