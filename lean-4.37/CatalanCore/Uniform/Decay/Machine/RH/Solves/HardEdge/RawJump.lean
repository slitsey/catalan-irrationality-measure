module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawFrame

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- Undoing the decoupling turns the active triangular band jump into the exact two physical row entries. -/
theorem rawFrame_band_jump (p : Beta.Tuple) {m w d z : ℂ} (E : Mat)
    (hm : m ≠ 0) (hw : w ≠ 0) :
    let ell := 2 * d / (w * Beta.z₂ z ^ p.g)
    let c := Beta.z₂ z ^ (2 * p.g)
    rawFrame p m w d E z = rawFrame p m (-w) d E z *
      (1 + Matrix.single 0 2 ell + Matrix.single 1 2 (c * ell)) := by
  let ell := 2 * d / (w * Beta.z₂ z ^ p.g)
  let c := Beta.z₂ z ^ (2 * p.g)
  have hq : Beta.z₂ z ^ p.g ≠ 0 := zpow_ne_zero _ (Solves.z₂_ne_zero z)
  have hc : c ≠ 0 := zpow_ne_zero _ (Solves.z₂_ne_zero z)
  have hcomm : (!![1, 2 / w; 0, 1] : Mat2) * activeWeight p d z =
      activeWeight p d z * !![1, ell; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [activeWeight, ell, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hje : embed02 (!![1, ell; 0, 1] : Mat2) = (1 + Matrix.single 0 2 ell : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed02, Matrix.single_apply, Matrix.one_apply]
  have hblock : embed02 (scaledEdge m w * activeWeight p d z) =
      embed02 (scaledEdge m (-w) * activeWeight p d z) * (1 + Matrix.single 0 2 ell) := by
    rw [scaledEdge_jump hm hw, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, embed02_mul, hje]
  have hspec : (1 + Matrix.single 0 2 ell : Mat) * spectatorWeight p z =
      spectatorWeight p z * (1 + Matrix.single 0 2 ell) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spectatorWeight, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply]
  have hdec : (1 + Matrix.single 0 2 ell : Mat) * decoupleInverse c =
      decoupleInverse c * (1 + Matrix.single 0 2 ell + Matrix.single 1 2 (c * ell)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decoupleInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;>
      field_simp <;> ring
  change E * embed02 (scaledEdge m w * activeWeight p d z) * spectatorWeight p z * decoupleInverse c =
    (E * embed02 (scaledEdge m (-w) * activeWeight p d z) * spectatorWeight p z * decoupleInverse c) * _
  rw [hblock]
  calc
    _ = E * embed02 (scaledEdge m (-w) * activeWeight p d z) *
        ((1 + Matrix.single 0 2 ell) * spectatorWeight p z) * decoupleInverse c := by noncomm_ring
    _ = _ := by rw [hspec]; simp only [Matrix.mul_assoc]; rw [hdec]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
