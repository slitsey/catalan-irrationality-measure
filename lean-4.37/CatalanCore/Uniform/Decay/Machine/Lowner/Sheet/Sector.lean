module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PositivePath

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

noncomputable def sectorRoot : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1/2 : ℝ) : ℂ)*I
noncomputable def sectorDirection (t : ℝ) : ℂ := ((1-t : ℝ) : ℂ)*sectorRoot + (t : ℂ)*I
noncomputable def sectorParameter (ρ t : ℝ) : ℂ := (ρ : ℂ)*sectorDirection t

theorem sectorRoot_cube : sectorRoot^3 = I := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hc := congrArg (fun x : ℝ => x * Real.sqrt 3) hs
  apply Complex.ext <;> norm_num [sectorRoot,pow_succ,mul_re,mul_im] <;> nlinarith

theorem sectorRoot_norm : ‖sectorRoot‖ = 1 := by
  have hh : ‖sectorRoot‖^2 = 1 := by
    rw [Complex.sq_norm,normSq_apply]
    norm_num [sectorRoot]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg sectorRoot]

theorem sectorDirection_continuous : Continuous sectorDirection := by unfold sectorDirection; fun_prop

theorem sectorParameter_continuous (ρ : ℝ) : Continuous (sectorParameter ρ) :=
  continuous_const.mul sectorDirection_continuous

theorem sectorParameter_im {ρ t : ℝ} (hρ : 0 < ρ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (sectorParameter ρ t).im := by
  have hh : (sectorParameter ρ t).im = ρ*((1-t)/2+t) := by norm_num [sectorParameter,sectorDirection,sectorRoot,mul_im] <;> ring_nf <;> simp
  rw [hh]
  nlinarith [ht.1,ht.2]

theorem sectorDirection_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖sectorDirection t‖ ≤ 1 := by
  calc
    ‖sectorDirection t‖ ≤ ‖((1-t : ℝ) : ℂ)*sectorRoot‖ + ‖(t : ℂ)*I‖ := norm_add_le _ _
    _ = (1-t)+t := by simp only [norm_mul,sectorRoot_norm,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    _ = 1 := by ring

theorem sectorParameter_norm {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖sectorParameter ρ t‖ ≤ ρ := by
  rw [sectorParameter,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ]
  exact (mul_le_mul_of_nonneg_left (sectorDirection_norm ht) hρ).trans_eq (mul_one _)

theorem sectorParameter_zero (ρ : ℝ) : sectorParameter ρ 0 = (ρ : ℂ)*sectorRoot := by simp [sectorParameter,sectorDirection]
theorem sectorParameter_one (ρ : ℝ) : sectorParameter ρ 1 = (ρ : ℂ)*I := by simp [sectorParameter,sectorDirection]

theorem sector_clock_zero (T ρ : ℝ) :
    (((T : ℂ)*I)*(sectorParameter ρ 0)^3).re = -T*ρ^3 := by
  rw [sectorParameter_zero,mul_pow,sectorRoot_cube]
  simp [mul_assoc,← ofReal_pow]

theorem sector_clock_one (T ρ : ℝ) :
    (((T : ℂ)*I)*(sectorParameter ρ 1)^3).re = T*ρ^3 := by
  rw [sectorParameter_one,mul_pow]
  norm_num [pow_succ,mul_assoc,← ofReal_pow]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sectorParameter_norm
