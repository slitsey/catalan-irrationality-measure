module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Boundary

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

private theorem sqrt_conjugate_lower {u : ℂ} (hu : u.im < 0) :
    Complex.sqrt ((starRingEnd ℂ) u) = (starRingEnd ℂ) (Complex.sqrt u) := by
  have hu0 : u ≠ 0 := by intro he; simpa [he] using hu
  have hc0 : (starRingEnd ℂ) u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu0
  have harg : u.arg ≠ Real.pi := ne_of_lt ((Complex.arg_neg_iff.mpr hu).trans Real.pi_pos)
  rw [sqrt_eq_exp hc0, sqrt_eq_exp hu0, Complex.log_conj u harg]
  rw [← Complex.exp_conj]
  congr 1
  have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    calc (starRingEnd ℂ) (2 : ℂ) = (starRingEnd ℂ) (1 + 1) := congrArg _ (by ring)
      _ = (starRingEnd ℂ) 1 + (starRingEnd ℂ) 1 := map_add _ _ _
      _ = 2 := by rw [map_one]; norm_num
  change (starRingEnd ℂ) (Complex.log u) / 2 = (starRingEnd ℂ) (Complex.log u / 2)
  rw [map_div₀, hc2]

/-- The raw discriminant on the real axis is positive real. -/
theorem real_raw_radical {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    Complex.sqrt ((x : ℂ) - a) * Complex.sqrt ((x : ℂ) - (starRingEnd ℂ) a) = (‖(x : ℂ) - a‖ : ℂ) := by
  have hu : ((x : ℂ) - a).im < 0 := by simpa using neg_neg_of_pos ha
  have hc : (x : ℂ) - (starRingEnd ℂ) a = (starRingEnd ℂ) ((x : ℂ) - a) := by simp
  rw [hc, sqrt_conjugate_lower hu, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn : ‖Complex.sqrt ((x : ℂ) - a)‖^2 = ‖(x : ℂ) - a‖ := by
    rw [← norm_pow, sqrt_square]
  rw [hn]

noncomputable def rawRealSheet (ξ η x : ℝ) : ℂ :=
  inverseSheet ξ η (x : ℂ) (‖(x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)‖ : ℂ)

theorem sheet_real_right (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : J < x) : sheet L ξ η J (x : ℂ) = rawRealSheet ξ η x := by
  unfold sheet radical
  rw [q_real_right L hJ hup hx, ha, real_raw_radical (by simpa using hη)]
  rfl

theorem sheet_real_left (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x < J) : sheet L ξ η J (x : ℂ) = deck (rawRealSheet ξ η x) := by
  have hz : (x : ℂ) ∉ L.range := real_not_mem_arc L hJ hup hx.ne
  have hr : (‖(x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)‖ : ℂ)^2 =
      ((x : ℂ) - (ξ : ℂ))^2 + (η : ℂ)^2 := by
    have hh := discriminant_square (by exact sqrt_square ((x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)))
    rwa [real_raw_radical (by simpa using hη)] at hh
  unfold sheet radical
  rw [q_real_left L hJ hup hx, ha, neg_mul, real_raw_radical (by simpa using hη)]
  exact inverseSheet_deck hη.ne' hr

theorem rawRealSheet_positive {ξ η : ℝ} (hη : 0 < η) (x : ℝ) :
    0 < (rawRealSheet ξ η x).re ∧ (rawRealSheet ξ η x).im = 0 := by
  have hn : |x-ξ| < ‖(x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)‖ := by
    have hne : ((x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)).im ≠ 0 := by
      simpa using neg_ne_zero.mpr hη.ne'
    simpa using Complex.abs_re_lt_norm.mpr hne
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  unfold rawRealSheet inverseSheet
  rw [show (x : ℂ) - (ξ : ℂ) + (‖(x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)‖ : ℂ) =
    ((x - ξ + ‖(x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)‖ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div]
  simp only [ofReal_re, ofReal_im, and_true]
  apply div_pos _ hη
  linarith [neg_abs_le (x-ξ)]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_real_right
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_real_left
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.rawRealSheet_positive
