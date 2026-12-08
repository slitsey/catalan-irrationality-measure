module
public import CatalanCore.Uniform.Decay.Machine.Lowner.PolynomialNorm
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory

/-- Separated samples controlled by a single L¹ norm. The disjoint short
intervals are a proof device on one fixed segment, not a cover of any design. -/
theorem separated_samples (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ t, 0 ≤ f t) (m : ℕ) :
    ∃ t : Fin (m + 1) → ℝ,
      (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ i j, i ≠ j → 1 / (2 * (m + 1 : ℕ) : ℝ) ≤ |t i - t j|) ∧
      ∀ i, f (t i) ≤ (2 * (m + 1 : ℕ) : ℝ) * ∫ u in Icc (0 : ℝ) 1, f u := by
  let δ : ℝ := 1 / (2 * (m + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : (2 * (m + 1 : ℕ) : ℝ) * δ = 1 := by dsimp [δ]; field_simp
  have hc : ∀ i : Fin (m + 1), ∃ t ∈ Icc ((2 * i.val : ℝ) * δ) ((2 * i.val + 1 : ℝ) * δ),
      f t ≤ δ⁻¹ * ∫ u in Icc (0 : ℝ) 1, f u := by
    intro i
    let a : ℝ := (2 * i.val : ℝ) * δ
    let b : ℝ := (2 * i.val + 1 : ℝ) * δ
    have hwidth : b - a = δ := by dsimp [a,b]; ring
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : b ≤ 1 := by
      have hi : (i.val : ℝ) + 1 ≤ (m + 1 : ℕ) := by exact_mod_cast i.isLt
      dsimp [b]
      nlinarith
    have hμ : volume (Icc a b) ≠ 0 := by rw [Real.volume_Icc, hwidth]; exact (ENNReal.ofReal_pos.mpr hδ).ne'
    have hμfin : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    obtain ⟨t, ht, hft⟩ := exists_le_setAverage hμ hμfin hf.integrableOn_Icc
    have hvol : volume.real (Icc a b) = δ := by simp [Real.volume_real_Icc, hwidth, hδ.le]
    rw [setAverage_eq, hvol, smul_eq_mul] at hft
    refine ⟨t, ht, hft.trans ?_⟩
    apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
    exact setIntegral_mono_set hf.integrableOn_Icc (ae_of_all _ hpos)
      (ae_of_all _ (Icc_subset_Icc ha hb))
  choose t ht hft using hc
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) + 1 ≤ (m + 1 : ℕ) := by exact_mod_cast i.isLt
    have hh := ht i
    constructor
    · exact (by positivity : (0 : ℝ) ≤ 2 * i.val * δ).trans hh.1
    · nlinarith [hh.2, mul_le_mul_of_nonneg_right hi hδ.le]
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hR : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_right hR hδ.le
      have hi := ht i; have hj := ht j
      change δ ≤ |t i - t j|
      nlinarith [(ht i).2, (ht j).1, neg_le_abs (t i - t j)]
    · have hR : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_right hR hδ.le
      have hi := ht i; have hj := ht j
      change δ ≤ |t i - t j|
      nlinarith [(ht i).1, (ht j).2, le_abs_self (t i - t j)]
  · intro i
    have hinv : δ⁻¹ = (2 * (m + 1 : ℕ) : ℝ) := by dsimp [δ]; simp
    simpa only [hinv] using hft i


/-- Evaluation is controlled by a fixed vertical segment. The explicit constant
has logarithm O(m log m) on every bounded set of evaluation points. -/
theorem polynomial_eval_sq_le_segment (p : Polynomial ℂ) {m : ℕ}
    (hdeg : p.natDegree ≤ m) (b z : ℂ) :
    ‖p.eval z‖ ^ 2 ≤
      (((m + 1 : ℕ) : ℝ) * ((‖z‖ + (‖b‖ + 1)) / (1 / (2 * (m + 1 : ℕ) : ℝ))) ^ m) ^ 2 *
        ((2 * (m + 1 : ℕ) : ℝ) * ∫ t in Icc (0 : ℝ) 1, ‖p.eval (b + (t : ℂ) * Complex.I)‖ ^ 2) := by
  let f : ℝ → ℝ := fun t => ‖p.eval (b + (t : ℂ) * Complex.I)‖ ^ 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfpos : ∀ t, 0 ≤ f t := fun t => sq_nonneg _
  obtain ⟨t, ht, hsep, hp⟩ := separated_samples f hf hfpos m
  let v : Fin (m + 1) → ℂ := fun i => b + (t i : ℂ) * Complex.I
  let J : ℝ := (2 * (m + 1 : ℕ) : ℝ) * ∫ t in Icc (0 : ℝ) 1, f t
  have hJ : 0 ≤ J := mul_nonneg (by positivity) (integral_nonneg hfpos)
  have hv (i : Fin (m + 1)) : ‖v i‖ ≤ ‖b‖ + 1 := by
    have h := norm_add_le b ((t i : ℂ) * Complex.I)
    have ht' : |t i| ≤ 1 := by rw [abs_of_nonneg (ht i).1]; exact (ht i).2
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h
    exact h.trans (add_le_add (le_refl ‖b‖) ht')
  have hvsep (i j : Fin (m + 1)) (hij : i ≠ j) :
      1 / (2 * (m + 1 : ℕ) : ℝ) ≤ ‖v i - v j‖ := by
    have he : v i - v j = ((t i - t j : ℝ) : ℂ) * Complex.I := by dsimp [v]; push_cast; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact hsep i j hij
  have hp' (i : Fin (m + 1)) : ‖p.eval (v i)‖ ≤ Real.sqrt J :=
    Real.le_sqrt_of_sq_le (hp i)
  let C : ℝ := ((m + 1 : ℕ) : ℝ) * ((‖z‖ + (‖b‖ + 1)) / (1 / (2 * (m + 1 : ℕ) : ℝ))) ^ m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh := polynomial_eval_le_nodes p hdeg v (by positivity) (by positivity) (Real.sqrt_nonneg J) hvsep hv hp' z
  have hh' : ‖p.eval z‖ ≤ C * Real.sqrt J := by dsimp [C]; nlinarith only [hh]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg J))).mpr hh'
  rw [mul_pow, Real.sq_sqrt hJ] at hsq
  exact hsq
end CatalanCore.Uniform.Decay.Machine.Lowner


