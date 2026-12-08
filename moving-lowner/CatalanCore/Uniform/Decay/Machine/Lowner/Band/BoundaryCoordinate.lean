module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Products
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def localQRoot (d : Data) (j : ℝ) (z : ℂ) : ℂ :=
  tipRoot d.η (j : ℂ)*(CoverAux.eval d.Q z/CoverAux.eval d.Q (d.z j)) ^ ((2 : ℂ)⁻¹)

noncomputable def localBaseInverse (d : Data) (j : ℝ) (z : ℂ) : ℂ :=
  (z-(d.ξ : ℂ)+localQRoot d j z)/(d.η : ℂ)

theorem Q_at_real_ne_zero (d : Data) (h : d.Admissible) (j : ℝ) :
    CoverAux.eval d.Q (d.z (j : ℂ)) ≠ 0 := by
  rw [Data.z_ofReal,eval_real]
  exact_mod_cast ne_of_gt (Q_eval_positive d h (d.realProjection j))

theorem tipRoot_at_real_square (d : Data) {j : ℝ} (hj : j ≠ 0) :
    tipRoot d.η (j : ℂ)^2 = CoverAux.eval d.Q (d.z j) := by
  rw [tipRoot_sq d.ξ d.η (by exact_mod_cast hj)]
  simp only [Data.Q,CoverAux.eval_add,CoverAux.eval_pow,CoverAux.eval_sub,CoverAux.eval_X,CoverAux.eval_C,
    Data.z,Complex.ofReal_pow]

theorem localQRoot_square (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) (z : ℂ) :
    localQRoot d j z^2 = CoverAux.eval d.Q z := by
  have hs : ((CoverAux.eval d.Q z/CoverAux.eval d.Q (d.z j)) ^ ((2 : ℂ)⁻¹))^2 =
      CoverAux.eval d.Q z/CoverAux.eval d.Q (d.z j) := by
    simpa only [Nat.cast_ofNat] using Complex.cpow_nat_inv_pow
      (CoverAux.eval d.Q z/CoverAux.eval d.Q (d.z j)) (by decide : (2 : ℕ) ≠ 0)
  rw [localQRoot,mul_pow,hs,tipRoot_at_real_square d hj]
  exact mul_div_cancel₀ _ (Q_at_real_ne_zero d h j)

theorem localQRoot_at_real (d : Data) (h : d.Admissible) (j : ℝ) :
    localQRoot d j (d.z j) = tipRoot d.η j := by
  simp only [localQRoot,div_self (Q_at_real_ne_zero d h j),Complex.one_cpow,mul_one]

theorem localQRoot_analytic (d : Data) (h : d.Admissible) (j : ℝ) :
    AnalyticAt ℂ (localQRoot d j) (d.z j) := by
  have hQ : AnalyticAt ℂ (fun z => CoverAux.eval d.Q z) (d.z (j : ℂ)) :=
    (Polynomial.differentiable (d.Q.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))
  have hp : AnalyticAt ℂ (fun z => (CoverAux.eval d.Q z/CoverAux.eval d.Q (d.z j))^((2 : ℂ)⁻¹)) (d.z j) := by
    apply (hQ.div analyticAt_const (Q_at_real_ne_zero d h j)).cpow analyticAt_const
    change CoverAux.eval d.Q (d.z j)/CoverAux.eval d.Q (d.z j) ∈ Complex.slitPlane
    rw [div_self (Q_at_real_ne_zero d h j)]
    simp [Complex.mem_slitPlane_iff]
  exact analyticAt_const.mul hp

theorem localBaseInverse_analytic (d : Data) (h : d.Admissible) (j : ℝ) :
    AnalyticAt ℂ (localBaseInverse d j) (d.z j) :=
  ((analyticAt_id.sub analyticAt_const).add (localQRoot_analytic d h j)).div analyticAt_const
    (by exact_mod_cast ne_of_gt h.η_pos)

theorem localBaseInverse_at_real (d : Data) (h : d.Admissible) (j : ℝ) :
    localBaseInverse d j (d.z j) = (j : ℂ) := by
  have hη : (d.η : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h.η_pos
  rw [localBaseInverse,localQRoot_at_real d h j]
  apply (div_eq_iff hη).mpr
  simp only [Data.z,projection,tipRoot]
  push_cast
  ring

theorem localBaseInverse_ne_zero (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) (z : ℂ) :
    localBaseInverse d j z ≠ 0 := by
  have hη : (d.η : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h.η_pos
  have hs := localQRoot_square d h hj z
  simp only [Data.Q,CoverAux.eval_add,CoverAux.eval_pow,CoverAux.eval_sub,CoverAux.eval_X,CoverAux.eval_C,
    Complex.ofReal_pow] at hs
  intro hz
  have hn := (div_eq_zero_iff.mp hz).resolve_right hη
  have hzero : (d.η : ℂ)^2 = 0 := by
    linear_combination -hs-(z-(d.ξ : ℂ)-localQRoot d j z)*hn
  exact (pow_ne_zero 2 hη) hzero

theorem localBaseInverse_projection (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) (z : ℂ) :
    d.z (localBaseInverse d j z) = z := by
  have hη : (d.η : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h.η_pos
  have hw := localBaseInverse_ne_zero d h hj z
  have hs := localQRoot_square d h hj z
  simp only [Data.Q,CoverAux.eval_add,CoverAux.eval_pow,CoverAux.eval_sub,CoverAux.eval_X,CoverAux.eval_C,
    Complex.ofReal_pow] at hs
  let b := (localQRoot d j z-(z-(d.ξ : ℂ)))/(d.η : ℂ)
  have hprod : localBaseInverse d j z*b = 1 := by
    change ((z-(d.ξ : ℂ)+localQRoot d j z)/(d.η : ℂ))*
      ((localQRoot d j z-(z-(d.ξ : ℂ)))/(d.η : ℂ)) = 1
    field_simp
    linear_combination hs
  have hinv : (localBaseInverse d j z)⁻¹ = b := by
    calc
      _ = (localBaseInverse d j z)⁻¹*(localBaseInverse d j z*b) := by rw [hprod,mul_one]
      _ = b := by rw [← mul_assoc,inv_mul_cancel₀ hw,one_mul]
  change (d.ξ : ℂ)+((d.η/2 : ℝ) : ℂ)*(localBaseInverse d j z-(localBaseInverse d j z)⁻¹) = z
  rw [hinv]
  dsimp only [localBaseInverse,b]
  push_cast
  field_simp
  <;> ring

theorem localBaseInverse_mem_upper (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    {z : ℂ} (hz : z ∈ upper) : localBaseInverse d j z ∈ upper := by
  by_contra hn
  have him : (localBaseInverse d j z).im ≤ 0 := le_of_not_gt hn
  have hsum : (localBaseInverse d j z).im+
      (localBaseInverse d j z).im/Complex.normSq (localBaseInverse d j z) ≤ 0 :=
    add_nonpos him (div_nonpos_of_nonpos_of_nonneg him (Complex.normSq_nonneg _))
  have hp := mul_nonpos_of_nonneg_of_nonpos (half_pos h.η_pos).le hsum
  have hp0 : (d.z (localBaseInverse d j z)).im ≤ 0 := by
    rw [Data.z,projection_im]
    exact hp
  rw [localBaseInverse_projection d h hj] at hp0
  exact (not_lt_of_ge hp0) hz

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
