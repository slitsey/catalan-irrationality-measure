module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Algebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix Filter Topology Set
open scoped Matrix.Norms.Operator

theorem triangular_norm_le (a b c d e : ℂ) :
    ‖triangular a b c d e‖ ≤ 1 + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  rw [Matrix.linfty_opNorm_def]
  let R : NNReal := ⟨1 + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖, by positivity⟩
  suffices h : Finset.univ.sup (fun i : Fin 4 => ∑ j : Fin 4, ‖triangular a b c d e i j‖₊) ≤ R by
    exact_mod_cast h
  apply Finset.sup_le
  intro i _
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnnorm]
  change (∑ j : Fin 4, ‖triangular a b c d e i j‖) ≤ 1 + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖
  fin_cases i <;> simp [triangular, Fin.sum_univ_succ] <;>
    linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d, norm_nonneg e]

theorem triangular_inverse_row_two (a b c d e : ℂ) :
    (triangular a b c d e)⁻¹ 2 = ![0, 0, 1, -c] := by
  rw [triangular_inverse]
  ext i
  fin_cases i <;> simp [triangular]

theorem triangular_inverse_row_three (a b c d e : ℂ) :
    (triangular a b c d e)⁻¹ 3 = ![0, 0, 0, 1] := by
  rw [triangular_inverse]
  ext i
  fin_cases i <;> simp [triangular]

/-- Inverse rows 2 and 3 do not involve either iterated primitive. -/
theorem triangular_inverse_last_rows (a b c d e : ℂ) :
    ‖(triangular a b c d e)⁻¹ 2‖ ≤ 1 + ‖c‖ ∧
      ‖(triangular a b c d e)⁻¹ 3‖ ≤ 1 := by
  rw [triangular_inverse_row_two, triangular_inverse_row_three]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i <;> simp <;> linarith [norm_nonneg c]
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> simp

theorem triangular_inverse_norm_le (a b c d e : ℂ) :
    ‖(triangular a b c d e)⁻¹‖ ≤
      1 + ‖a‖ + ‖b‖ + ‖c‖ + (‖a‖ * ‖c‖ + ‖d‖) + (‖b‖ * ‖c‖ + ‖e‖) := by
  rw [triangular_inverse]
  have h := triangular_norm_le (-a) (-b) (-c) (a * c - d) (b * c - e)
  simp only [norm_neg] at h
  have hd := norm_sub_le (a * c) d
  have he := norm_sub_le (b * c) e
  rw [norm_mul] at hd he
  linarith

/-- Scalar convergence controls the complete frame and its inverse. -/
theorem triangular_tendsto {ι : Type*} {l : Filter ι} {a b c d e : ι → ℂ}
    {A B C D E : ℂ} (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hd : Tendsto d l (𝓝 D)) (he : Tendsto e l (𝓝 E)) :
    Tendsto (fun z => triangular (a z) (b z) (c z) (d z) (e z)) l (𝓝 (triangular A B C D E)) := by
  have hsum (a b c d e : ℂ) : triangular a b c d e =
      1 + a • (Matrix.single 0 2 1 : Mat) + b • (Matrix.single 1 2 1 : Mat) +
        c • (Matrix.single 2 3 1 : Mat) + d • (Matrix.single 0 3 1 : Mat) +
        e • (Matrix.single 1 3 1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [triangular, Matrix.one_apply, Matrix.single_apply]
  simp_rw [hsum]
  exact ((((tendsto_const_nhds.add (ha.smul tendsto_const_nhds)).add
    (hb.smul tendsto_const_nhds)).add (hc.smul tendsto_const_nhds)).add
    (hd.smul tendsto_const_nhds)).add (he.smul tendsto_const_nhds)

theorem triangular_tendsto_one {ι : Type*} {l : Filter ι} {a b c d e : ι → ℂ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun z => triangular (a z) (b z) (c z) (d z) (e z)) l (𝓝 1) ∧
    Tendsto (fun z => (triangular (a z) (b z) (c z) (d z) (e z))⁻¹) l (𝓝 1) := by
  constructor
  · simpa only [triangular_zero] using triangular_tendsto ha hb hc hd he
  · simp only [triangular_inverse]
    simpa only [mul_zero, sub_zero, triangular_zero, zero_mul, neg_zero] using
      triangular_tendsto ha.neg hb.neg hc.neg ((ha.mul hc).sub hd) ((hb.mul hc).sub he)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
