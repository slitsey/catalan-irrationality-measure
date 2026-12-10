module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneTupleDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneErrorDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.DecayRadius

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology CatalanMeasure.Parametric

theorem exists_one_decay_radius {P : Parameters} (hP : Admissible P) (c M : ℝ)
    (hc : 0 ≤ c) (hM : 0 < M) :
    ∃ R : ℝ, 0 < R ∧ R < M ∧ R ≤ 1 ∧
      (oneNominalPower P : ℝ) * Real.log 2 + (P.g0 : ℝ) * Real.log 3 +
        (P.h0 : ℝ) * Real.log R + c < 0 ∧
      (P.b0 : ℝ) * Real.log 2 + (P.q0 : ℝ) * Real.log R + c < 0 := by
  let A := (oneNominalPower P : ℝ) * Real.log 2 + (P.g0 : ℝ) * Real.log 3
  let B := (P.b0 : ℝ) * Real.log 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨R, hR, hRM, hR1, hr⟩ := exists_zero_decay_radius 1 0 (by decide) (A + B + c) M hM
  have hr' : Real.log R + A + B + c < 0 := by simpa only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, add_assoc] using hr
  have hlog : Real.log R ≤ 0 := Real.log_nonpos hR.le hR1
  have hh : (1 : ℝ) ≤ P.h0 := by exact_mod_cast hP.2.2.2.1
  have hq : (1 : ℝ) ≤ P.q0 := by exact_mod_cast hP.2.2.1
  have hhl : (P.h0 : ℝ) * Real.log R ≤ Real.log R := by nlinarith
  have hql : (P.q0 : ℝ) * Real.log R ≤ Real.log R := by nlinarith
  exact ⟨R, hR, hRM, hR1, by change A + _ + c < 0; linarith, by change B + _ + c < 0; linarith⟩

theorem one_uniform_error_decay {P : Parameters} (hP : Admissible P) {R c : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c)
    (hr : (oneNominalPower P : ℝ) * Real.log 2 + (P.g0 : ℝ) * Real.log 3 + (P.h0 : ℝ) * Real.log R + c < 0)
    (hq : (P.b0 : ℝ) * Real.log 2 + (P.q0 : ℝ) * Real.log R + c < 0)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ o : Offset P,
      64 * oneLogError K (oneRowScale P R j o) (oneColumnScale P R j o) * Real.exp (c * j) ≤ ε := by
  rw [Filter.eventually_all]
  intro o
  have ht := (oneLogError_exponential_decay K c hc
    (fun j => oneRowScale P R j o) (fun j => oneColumnScale P R j o)
    (fun j => one_row_scale_nonneg P hR.le j o) (fun j => one_column_scale_nonneg P hR.le j o)
    (one_row_scale_decay hP hR c hr o) (one_column_scale_decay hP hR c hq o)).const_mul 64
  simp only [mul_zero] at ht
  have hh := ht.eventually (Iio_mem_nhds hε)
  filter_upwards [hh] with j hj
  exact (by simpa only [mul_assoc] using hj.le)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
