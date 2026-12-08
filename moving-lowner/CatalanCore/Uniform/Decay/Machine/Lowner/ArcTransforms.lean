module
public import CatalanCore.Uniform.Decay.Machine.Lowner.PhysicalArc
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set
open scoped NNReal

private theorem locallyLip_comp {γ : ℝ → ℂ} {s : Set ℝ} {F : ℂ → ℂ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hγ : LocallyLipschitzOn s γ) : LocallyLipschitzOn s (F ∘ γ) := by
  intro t ht
  obtain ⟨L, u, hu, hL⟩ := hγ ht
  exact ⟨K * L, u, hu, hF.comp_lipschitzOnWith hL⟩

def OrientedArc.reflect {x σ : ℝ} (P : OrientedArc x σ) : OrientedArc x (-σ) where
  γ := fun t => star (P.γ t)
  locallyLip := by
    simpa only [Function.comp_def, Complex.star_def] using locallyLip_comp Complex.isometry_conj.lipschitzWith P.locallyLip
  start := by simp [P.start]
  B := P.B
  cone := by simpa [Complex.star_def] using P.cone
  T := P.T
  T_pos := P.T_pos
  p := star P.p
  d := star P.d
  p_pos := by simpa [Complex.star_def] using P.p_pos
  d_pos := by simpa [Complex.star_def] using P.d_pos
  tail := by intro t ht; simp [P.tail t ht]

noncomputable def OrientedArc.scale {x σ : ℝ} (P : OrientedArc x σ) (c : ℝ) (hc : 0 < c) :
    OrientedArc (c * x) σ where
  γ := fun t => (c : ℂ) * P.γ t
  locallyLip := by
    have hmul : LipschitzWith ‖(c : ℂ)‖₊ (fun z : ℂ => (c : ℂ) * z) := by
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro z w
      rw [← mul_sub, norm_mul]
      rfl
    exact locallyLip_comp hmul P.locallyLip
  start := by rw [P.start]; push_cast; rfl
  B := P.B
  cone := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left (P.cone t ht) hc.le
    have he : |c * (P.γ t).re - c * x| = c * |(P.γ t).re - x| := by
      rw [← mul_sub, abs_mul, abs_of_pos hc]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.mul_im, zero_add, add_zero, he, mul_assoc, mul_left_comm] using h
  T := P.T
  T_pos := P.T_pos
  p := (c : ℂ) * P.p
  d := (c : ℂ) * P.d
  p_pos := by simpa [mul_assoc, mul_left_comm] using mul_pos hc P.p_pos
  d_pos := by simpa [mul_assoc, mul_left_comm] using mul_pos hc P.d_pos
  tail := by intro t ht; rw [P.tail t ht]; ring

end CatalanCore.Uniform.Decay.Machine.Lowner


