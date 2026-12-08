module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Algebra

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

private theorem sqrt_quadrant {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (Complex.sqrt z).re ∧ 0 ≤ (Complex.sqrt z).im := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [hz, if_pos, one_mul, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add]
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

/-- A square tending to one determines the positive branch if its real part is nonnegative. -/
theorem tendsto_one_of_square {ι : Type*} {l : Filter ι} {f : ι → ℂ}
    (hsq : Tendsto (fun i => f i ^ 2) l (𝓝 1)) (hre : ∀ᶠ i in l, 0 ≤ (f i).re) :
    Tendsto f l (𝓝 1) := by
  have hb : ∀ᶠ i in l, ‖f i - 1‖ ≤ Real.sqrt ‖f i ^ 2 - 1‖ := by
    filter_upwards [hre] with i hi
    have hpn : ‖f i - 1‖ ≤ ‖f i + 1‖ := by
      have h1 := Complex.sq_norm (f i - 1)
      have h2 := Complex.sq_norm (f i + 1)
      simp only [normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im, sub_zero, add_zero] at h1 h2
      nlinarith [norm_nonneg (f i - 1), norm_nonneg (f i + 1)]
    have hm : ‖f i ^ 2 - 1‖ = ‖f i - 1‖ * ‖f i + 1‖ := by
      rw [← norm_mul]
      congr 1
      ring
    apply Real.le_sqrt_of_sq_le
    rw [hm]
    nlinarith [norm_nonneg (f i - 1)]
  have hl : Tendsto (fun i => Real.sqrt ‖f i ^ 2 - 1‖) l (𝓝 0) := by
    simpa using (hsq.sub_const 1).norm.sqrt
  have he : Tendsto (fun i => ‖f i - 1‖) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb hl
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr he

/-- Principal upper-half-plane roots have their usual normalization at infinity,
uniformly for all directions in the upper half-plane. -/
theorem sqrt_ratio_tendsto {ι : Type*} {l : Filter ι} {z : ι → ℂ} {c : ℂ}
    (hc : c.im ≤ 0) (hz : ∀ᶠ i in l, 0 < (z i).im)
    (hn : Tendsto (fun i => ‖z i‖) l atTop) :
    Tendsto (fun i => Complex.sqrt (z i - c) / Complex.sqrt (z i)) l (𝓝 1) := by
  have hcz : Tendsto (fun i => c / z i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div] using tendsto_const_nhds.div_atTop hn
  apply tendsto_one_of_square
  · have hl : Tendsto (fun i => 1 - c / z i) l (𝓝 (1 : ℂ)) := by simpa using tendsto_const_nhds.sub hcz
    apply hl.congr'
    filter_upwards [hz] with i hi
    have hzi : z i ≠ 0 := by intro he; simpa [he] using hi
    rw [div_pow, sqrt_square, sqrt_square]
    field_simp
  · filter_upwards [hz] with i hi
    obtain ⟨ha, hb⟩ := sqrt_quadrant (show 0 ≤ (z i).im from hi.le)
    obtain ⟨hd, he⟩ := sqrt_quadrant (show 0 ≤ (z i - c).im by simp only [sub_im]; linarith)
    rw [Complex.div_re]
    exact add_nonneg (div_nonneg (mul_nonneg hd ha) (normSq_nonneg _))
      (div_nonneg (mul_nonneg he hb) (normSq_nonneg _))

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sqrt_ratio_tendsto
