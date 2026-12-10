module

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Model

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.AiryProof

open Complex Filter Topology Bornology Set

theorem rotation_log {z ν : ℂ} {t : ℝ} (hz : z ≠ 0)
    (hν : ν = exp ((t : ℂ) * I))
    (hlo : -Real.pi < z.arg + t) (hhi : z.arg + t ≤ Real.pi) :
    log (ν * z) = log z + (t : ℂ) * I := by
  have he : ν * z = exp (log z + (t : ℂ) * I) := by
    rw [exp_add, exp_log hz, ← hν, mul_comm]
  rw [he]
  apply log_exp
  · simpa [Complex.log_im] using hlo
  · simpa [Complex.log_im] using hhi

theorem rotation_arg {z ν : ℂ} {t : ℝ} (hz : z ≠ 0)
    (hν : ν = exp ((t : ℂ) * I))
    (hlo : -Real.pi < z.arg + t) (hhi : z.arg + t ≤ Real.pi) :
    (ν * z).arg = z.arg + t := by
  have h := congrArg Complex.im (rotation_log hz hν hlo hhi)
  simpa [Complex.log_im] using h

theorem rotation_cpow {z ν : ℂ} {t : ℝ} (hz : z ≠ 0)
    (hν : ν = exp ((t : ℂ) * I))
    (hlo : -Real.pi < z.arg + t) (hhi : z.arg + t ≤ Real.pi) (p : ℂ) :
    (ν * z) ^ p = exp ((t : ℂ) * I * p) * z ^ p := by
  have hn : ν * z ≠ 0 := by rw [hν]; exact mul_ne_zero (exp_ne_zero _) hz
  rw [cpow_def_of_ne_zero hn, rotation_log hz hν hlo hhi,
    cpow_def_of_ne_zero hz, add_mul, exp_add, mul_comm]

theorem rotation_normalized {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {ν c s : ℂ}
    (hν : ‖ν‖ = 1) (hc : c ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (ha : ∀ᶠ z in l, |(ν * z).arg| ≤ Real.pi - δ)
    (hp : ∀ᶠ z in l, (ν * z) ^ (1 / 4 : ℂ) = c * z ^ (1 / 4 : ℂ))
    (hs : ∀ᶠ z in l, phase (ν * z) = s * phase z) :
    Tendsto (fun z : ℂ => z ^ (1 / 4 : ℂ) * rotated ν z * exp (s * phase z))
      l (𝓝 (ν / c * scale)) ∧
    Tendsto (fun z : ℂ => z ^ (-1 / 4 : ℂ) * deriv (rotated ν) z * exp (s * phase z))
      l (𝓝 (-(ν ^ 2 * c) * scale)) := by
  have ht : Tendsto (fun z : ℂ => ν * z) l (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [norm_mul, hν, one_mul] using
      (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left hl
  have harg : ∀ᶠ w in Filter.map (fun z : ℂ => ν * z) l,
      |w.arg| ≤ Real.pi - δ := ha
  have h0 := (normalized_ai ht hδ0 hδ harg).comp
    (tendsto_map : Tendsto (fun z : ℂ => ν * z) l (Filter.map (fun z : ℂ => ν * z) l))
  have h1 := (normalized_ai_deriv ht hδ0 hδ harg).comp
    (tendsto_map : Tendsto (fun z : ℂ => ν * z) l (Filter.map (fun z : ℂ => ν * z) l))
  constructor
  · have h := (tendsto_const_nhds (x := ν / c)).mul h0
    apply h.congr'
    filter_upwards [hp, hs] with z hp hs
    simp only [Function.comp_def, rotated, hs, hp]
    field_simp
    <;> ring
  · have h := (tendsto_const_nhds (x := ν ^ 2 * c)).mul h1
    simp only [mul_neg, neg_mul] at h
    simp only [neg_mul]
    apply h.congr'
    filter_upwards [hp, hs] with z hp hs
    simp only [Function.comp_def, rotated_deriv, hs,
      show (-1 / 4 : ℂ) = -(1 / 4) by norm_num, cpow_neg, hp, mul_inv_rev]
    field_simp
    <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.AiryProof
