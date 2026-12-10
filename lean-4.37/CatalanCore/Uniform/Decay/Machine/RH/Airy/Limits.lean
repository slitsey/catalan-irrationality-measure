module

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.IntegerRotation

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.AiryProof

open Complex Filter Topology Bornology Set Matrix AiryPort AiryPort.R7
open scoped Matrix.Norms.Operator

def normalize (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z ^ (1 / 4 : ℂ), 0; 0, z ^ (-1 / 4 : ℂ)] * F z *
    !![exp (phase z), 0; 0, exp (-(phase z))]

theorem matrix_limit {l : Filter ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : Tendsto (fun z => z ^ (1 / 4 : ℂ) * F z 0 0 * exp (phase z)) l (𝓝 scale))
    (h01 : Tendsto (fun z => z ^ (1 / 4 : ℂ) * F z 0 1 * exp (-(phase z))) l (𝓝 (I * scale)))
    (h10 : Tendsto (fun z => z ^ (-1 / 4 : ℂ) * F z 1 0 * exp (phase z)) l (𝓝 (-scale)))
    (h11 : Tendsto (fun z => z ^ (-1 / 4 : ℂ) * F z 1 1 * exp (-(phase z))) l (𝓝 (I * scale))) :
    Tendsto (normalize F) l (𝓝 normalization) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [normalize, normalization, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h00
  · simpa [normalize, normalization, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h01
  · simpa [normalize, normalization, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h10
  · simpa [normalize, normalization, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h11

theorem upper_lens (z : ℂ) : upper z * !![1, 0; -1, 1] =
    !![-rotated (rot 1) z, -rotated (rot (-1)) z;
       -deriv (rotated (rot 1)) z, -deriv (rotated (rot (-1))) z] := by
  have h0 := airyAi_connection z
  have h1 := connection_deriv z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp [rotated]
    linear_combination h0
  · linear_combination h1

theorem lower_lens (z : ℂ) : lower z * !![1, 0; 1, 1] =
    !![-rotated (rot (-1)) z, rotated (rot 1) z;
       -deriv (rotated (rot (-1))) z, deriv (rotated (rot 1)) z] := by
  have h0 := airyAi_connection z
  have h1 := connection_deriv z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp [rotated]
    linear_combination h0
  · linear_combination h1

theorem upper_second {l : Filter ℂ} (hl : l ≤ cobounded ℂ)
    (ha : ∀ᶠ z in l, 0 ≤ z.arg) :
    Tendsto (fun z : ℂ => z ^ (1 / 4 : ℂ) * (-rotated (rot (-1)) z) * exp (-(phase z)))
      l (𝓝 (I * scale)) ∧
    Tendsto (fun z : ℂ => z ^ (-1 / 4 : ℂ) * (-deriv (rotated (rot (-1))) z) * exp (-(phase z)))
      l (𝓝 (I * scale)) := by
  have hr := integer_rotation_limits hl (-1) (δ := Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by
      filter_upwards [ha] with z ha
      norm_num only [angle, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
      rw [abs_le]
      constructor <;> linarith [Complex.arg_le_pi z])
  norm_num [turn_neg_one] at hr
  constructor
  · convert hr.1.neg using 1 <;> simp [neg_div] <;> ring
  · convert hr.2.neg using 1 <;> simp [neg_div] <;> ring

theorem lower_second {l : Filter ℂ} (hl : l ≤ cobounded ℂ)
    (ha : ∀ᶠ z in l, z.arg ≤ 0) :
    Tendsto (fun z : ℂ => z ^ (1 / 4 : ℂ) * rotated (rot 1) z * exp (-(phase z)))
      l (𝓝 (I * scale)) ∧
    Tendsto (fun z : ℂ => z ^ (-1 / 4 : ℂ) * deriv (rotated (rot 1)) z * exp (-(phase z)))
      l (𝓝 (I * scale)) := by
  have hr := integer_rotation_limits hl 1 (δ := Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by
      filter_upwards [ha] with z ha
      norm_num only [angle, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
      rw [abs_le]
      constructor <;> linarith [Complex.neg_pi_lt_arg z])
  norm_num [turn_one] at hr
  simpa only [neg_div] using hr

theorem upper_limit {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (ha : ∀ᶠ z in l, 0 ≤ z.arg ∧ z.arg ≤ Real.pi - θ) :
    Tendsto (normalize upper) l (𝓝 normalization) := by
  have harg : ∀ᶠ z in l, |z.arg| ≤ Real.pi - θ := ha.mono fun z hz => by
    simpa only [abs_of_nonneg hz.1] using hz.2
  have hs := upper_second hl (ha.mono fun z hz => hz.1)
  exact matrix_limit (normalized_ai hl hθ.1 (by linarith [hθ.2, Real.pi_pos]) harg) hs.1
    (normalized_ai_deriv hl hθ.1 (by linarith [hθ.2, Real.pi_pos]) harg) hs.2

theorem lower_limit {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (ha : ∀ᶠ z in l, -Real.pi + θ ≤ z.arg ∧ z.arg ≤ 0) :
    Tendsto (normalize lower) l (𝓝 normalization) := by
  have harg : ∀ᶠ z in l, |z.arg| ≤ Real.pi - θ := ha.mono fun z hz => by
    rw [abs_of_nonpos hz.2]
    linarith [hz.1]
  have hs := lower_second hl (ha.mono fun z hz => hz.2)
  exact matrix_limit (normalized_ai hl hθ.1 (by linarith [hθ.2, Real.pi_pos]) harg) hs.1
    (normalized_ai_deriv hl hθ.1 (by linarith [hθ.2, Real.pi_pos]) harg) hs.2

theorem upper_lens_limit {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (ha : ∀ᶠ z in l, Real.pi / 3 + θ ≤ z.arg ∧ z.arg ≤ Real.pi) :
    Tendsto (normalize (fun z => upper z * !![1, 0; -1, 1])) l (𝓝 normalization) := by
  have hr := integer_rotation_limits hl (-2) hθ.1 (by linarith [hθ.2, Real.pi_pos]) (by
    filter_upwards [ha] with z ha
    norm_num only [angle, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hθ.2, Real.pi_pos])
  norm_num [turn_neg_two] at hr
  have hs := upper_second hl (ha.mono fun z hz => by linarith [hz.1, hθ.1, Real.pi_pos])
  apply matrix_limit
  · convert hr.1.neg using 1 <;> simp [upper_lens, neg_div] <;> ring
  · simpa [upper_lens] using hs.1
  · convert hr.2.neg using 1 <;> simp [upper_lens, neg_div] <;> ring
  · simpa [upper_lens] using hs.2

theorem lower_lens_limit {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (ha : ∀ᶠ z in l, -Real.pi < z.arg ∧ z.arg ≤ -(Real.pi / 3 + θ)) :
    Tendsto (normalize (fun z => lower z * !![1, 0; 1, 1])) l (𝓝 normalization) := by
  have hr := integer_rotation_limits hl 2 hθ.1 (by linarith [hθ.2, Real.pi_pos]) (by
    filter_upwards [ha] with z ha
    norm_num only [angle, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hθ.2, Real.pi_pos])
  norm_num [turn_two] at hr
  have hs := lower_second hl (ha.mono fun z hz => by linarith [hz.2, hθ.1, Real.pi_pos])
  apply matrix_limit
  · convert hr.1.neg using 1 <;> simp [lower_lens, neg_div] <;> ring
  · simpa [lower_lens] using hs.1
  · convert hr.2.neg using 1 <;> simp [lower_lens, neg_div] <;> ring
  · simpa [lower_lens] using hs.2

end CatalanCore.Uniform.Decay.Machine.RH.AiryProof
