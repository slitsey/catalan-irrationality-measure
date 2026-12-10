module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Algebra
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

/-- The derivative selects the negative cube root of the cubic clock. -/
theorem negative_cube_root_of_deriv {u : ℂ → ℂ} (hu : HasDerivAt u (-1) 0) (hu0 : u 0 = 0)
    (hcube : ∀ᶠ z in 𝓝 (0 : ℂ), u z ^ 3 = -z^3) :
    ∀ᶠ z in 𝓝 (0 : ℂ), u z = -z := by
  have hr : Tendsto (fun z : ℂ => u z / z) (𝓝[≠] (0 : ℂ)) (𝓝 (-1 : ℂ)) := by
    simpa only [hu0, zero_add, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hu.tendsto_slope_zero
  have hp : Tendsto (fun z : ℂ => (u z/z)^2-u z/z+1) (𝓝[≠] (0 : ℂ)) (𝓝 (3 : ℂ)) := by
    convert ((hr.pow 2).sub hr).add_const (1 : ℂ) using 1 <;> norm_num
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (u z/z)^2-u z/z+1 ≠ 0 :=
    hp.eventually (isOpen_ne.mem_nhds (by norm_num : (3 : ℂ) ≠ 0))
  have hfinal : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z = -z := by
    filter_upwards [he,nhdsWithin_le_nhds hcube,self_mem_nhdsWithin] with z hz hc hn
    have hzn : z ≠ 0 := hn
    have hq : (u z)^2-u z*z+z^2 ≠ 0 := by
      intro hzero
      apply hz
      field_simp
      linear_combination hzero
    have hf : (u z+z)*((u z)^2-u z*z+z^2)=0 := by linear_combination hc
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hf).resolve_right hq)
  rw [nhdsWithin, eventually_inf_principal] at hfinal
  filter_upwards [hfinal] with z hz
  by_cases he : z = 0
  · simp [he,hu0]
  · exact hz he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.negative_cube_root_of_deriv
