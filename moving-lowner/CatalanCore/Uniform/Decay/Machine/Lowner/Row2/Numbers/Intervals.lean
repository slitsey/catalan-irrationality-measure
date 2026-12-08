module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers.Defs

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

open Set

private theorem scaled_interval {l x u : ℝ} (h : l ≤ x ∧ x ≤ u) (r : ℝ) :
    min (r * l) (r * u) ≤ r * x ∧ r * x ≤ max (r * l) (r * u) := by
  by_cases hr : 0 ≤ r
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hr),
      (mul_le_mul_of_nonneg_left h.2 hr).trans (le_max_right _ _)⟩
  · have hr' : r ≤ 0 := le_of_not_ge hr
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hr'),
      (mul_le_mul_of_nonpos_left h.1 hr').trans (le_max_left _ _)⟩

def quadLower (u v w : ℚ) : ℚ :=
  u + min (v * sLo) (v * sHi) + min (w * sLo ^ 2) (w * sHi ^ 2)

def quadUpper (u v w : ℚ) : ℚ :=
  u + max (v * sLo) (v * sHi) + max (w * sLo ^ 2) (w * sHi ^ 2)

theorem quad_interval (u v w : ℚ) {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) :
    (quadLower u v w : ℝ) ≤ quad u v w s ∧ quad u v w s ≤ (quadUpper u v w : ℝ) := by
  have h0 : 0 ≤ (sLo : ℝ) := by norm_num [sLo]
  have hs0 : 0 ≤ s := h0.trans hs.1
  have hsq : (sLo : ℝ) ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ (sHi : ℝ) ^ 2 :=
    ⟨pow_le_pow_left₀ h0 hs.1 2, pow_le_pow_left₀ hs0 hs.2 2⟩
  have hv := scaled_interval hs (v : ℝ)
  have hw := scaled_interval hsq (w : ℝ)
  unfold quadLower quadUpper quad
  push_cast
  constructor <;> linarith [hv.1, hv.2, hw.1, hw.2]

private theorem v_lower : vLo ≤ quadLower v0 v1 v2 := by decide +kernel
private theorem v_upper : quadUpper v0 v1 v2 ≤ vHi := by decide +kernel
private theorem A_lower : ALo ≤ quadLower A0 A1 A2 := by decide +kernel
private theorem A_upper : quadUpper A0 A1 A2 ≤ AHi := by decide +kernel
private theorem xi_lower : xiLo ≤ quadLower xi0 xi1 xi2 := by decide +kernel
private theorem xi_upper : quadUpper xi0 xi1 xi2 ≤ xiHi := by decide +kernel
private theorem h_lower : etaLo ^ 2 ≤ quadLower h0 h1 h2 := by decide +kernel
private theorem h_upper : quadUpper h0 h1 h2 ≤ etaHi ^ 2 := by decide +kernel

theorem v_interval {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) :
    vFn s ∈ Icc (vLo : ℝ) vHi := by
  have h := quad_interval v0 v1 v2 hs
  exact ⟨((Rat.cast_le (K := ℝ)).mpr v_lower).trans h.1,
    h.2.trans ((Rat.cast_le (K := ℝ)).mpr v_upper)⟩

theorem A_interval {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) :
    AFn s ∈ Icc (ALo : ℝ) AHi := by
  have h := quad_interval A0 A1 A2 hs
  exact ⟨((Rat.cast_le (K := ℝ)).mpr A_lower).trans h.1,
    h.2.trans ((Rat.cast_le (K := ℝ)).mpr A_upper)⟩

theorem xi_interval {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) :
    xiFn s ∈ Icc (xiLo : ℝ) xiHi := by
  have h := quad_interval xi0 xi1 xi2 hs
  exact ⟨((Rat.cast_le (K := ℝ)).mpr xi_lower).trans h.1,
    h.2.trans ((Rat.cast_le (K := ℝ)).mpr xi_upper)⟩

theorem etaSq_interval {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) :
    (etaLo : ℝ) ^ 2 ≤ hFn s ∧ hFn s ≤ (etaHi : ℝ) ^ 2 := by
  have h := quad_interval h0 h1 h2 hs
  have hl := (Rat.cast_le (K := ℝ)).mpr h_lower
  have hu := (Rat.cast_le (K := ℝ)).mpr h_upper
  push_cast at hl hu
  exact ⟨hl.trans h.1, h.2.trans hu⟩

theorem eta_interval {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) :
    Real.sqrt (hFn s) ∈ Icc (etaLo : ℝ) etaHi := by
  have h := etaSq_interval hs
  have hpos : 0 < hFn s := lt_of_lt_of_le (by norm_num [etaLo]) h.1
  have he := Real.sq_sqrt hpos.le
  have hn := Real.sqrt_nonneg (hFn s)
  have hl : 0 < (etaLo : ℝ) := by norm_num [etaLo]
  have hu : 0 < (etaHi : ℝ) := by norm_num [etaHi]
  constructor <;> nlinarith

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers
