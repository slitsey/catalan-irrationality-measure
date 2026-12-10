module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.GapJump

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

theorem rootFrame_band_jump (p : Beta.Tuple) {m w q : ℂ} (d s : ℂ) (E : Mat)
    (hm : m ≠ 0) (hw : w ≠ 0) (hq : q ≠ 0) :
    let ell := 2 * d / (w * q ^ p.g)
    let c := q ^ (2 * p.g)
    rootFrame p m w d E q s = rootFrame p m (-w) d E q s *
      (1 + Matrix.single 0 2 ell + Matrix.single 1 2 (c * ell)) := by
  let ell := 2 * d / (w * q ^ p.g)
  let c := q ^ (2 * p.g)
  have hc0 : c ≠ 0 := zpow_ne_zero _ hq
  let D := Matrix.diagonal (![q ^ p.g, d] : Fin 2 → ℂ)
  let S := Matrix.diagonal (![1, s * q ^ (-p.g), 1, 1] : Fin 4 → ℂ)
  have hcomm : (!![1, 2 / w; 0, 1] : Mat2) * D = D * !![1, ell; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, ell, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;> field_simp <;> ring
  have hje : embed02 (!![1, ell; 0, 1] : Mat2) = (1 + Matrix.single 0 2 ell : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed02, Matrix.single_apply, Matrix.one_apply]
  have hblock : embed02 (scaledEdge m w * D) =
      embed02 (scaledEdge m (-w) * D) * (1 + Matrix.single 0 2 ell) := by
    rw [scaledEdge_jump hm hw, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, embed02_mul, hje]
  have hspec : (1 + Matrix.single 0 2 ell : Mat) * S = S * (1 + Matrix.single 0 2 ell) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have hdec : (1 + Matrix.single 0 2 ell : Mat) * decoupleInverse c =
      decoupleInverse c * (1 + Matrix.single 0 2 ell + Matrix.single 1 2 (c * ell)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decoupleInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;>
      field_simp [hc0] <;> ring
  change E * embed02 (scaledEdge m w * D) * S * decoupleInverse c =
    (E * embed02 (scaledEdge m (-w) * D) * S * decoupleInverse c) * _
  rw [hblock]
  calc
    _ = E * embed02 (scaledEdge m (-w) * D) * ((1 + Matrix.single 0 2 ell) * S) * decoupleInverse c := by noncomm_ring
    _ = _ := by rw [hspec]; simp only [Matrix.mul_assoc]; rw [hdec]

theorem rootFrame_gap_jump (p : Beta.Tuple) (m w d s : ℂ) (E : Mat) {q : ℂ} (hq : q ≠ 0) :
    rootFrame p m w d E q s = rootFrame p m w d E q⁻¹ (-s) *
      (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat) := by
  have hc : q ^ (2 * p.g) = (q ^ p.g) ^ (2 : ℕ) := by
    rw [two_mul, zpow_add₀ hq]
    ring
  have he := raw_gap_exchange (scaledEdge m w) E (q := q ^ p.g) (zpow_ne_zero p.g hq) s d
  simpa only [rootFrame, _root_.zpow_neg, _root_.inv_zpow, hc, inv_inv] using he

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


