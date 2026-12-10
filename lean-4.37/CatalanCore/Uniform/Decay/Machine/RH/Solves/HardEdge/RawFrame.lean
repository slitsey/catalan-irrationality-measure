module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Algebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Embedding
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScaledFormula
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

noncomputable def activeWeight (p : Beta.Tuple) (d z : ℂ) : Mat2 :=
  !![Beta.z₂ z ^ p.g, 0; 0, d]

noncomputable def spectatorWeight (p : Beta.Tuple) (z : ℂ) : Mat :=
  Matrix.diagonal (![1, Beta.sq z * Beta.z₂ z ^ (-p.g), 1, 1] : Fin 4 → ℂ)

/-- The raw hard-edge frame: active zero-two block, scalar spectator, and the pole-free decoupling basis. -/
noncomputable def rawFrame (p : Beta.Tuple) (m w d : ℂ) (E : Mat) (z : ℂ) : Mat :=
  E * embed02 (scaledEdge m w * activeWeight p d z) * spectatorWeight p z *
    decoupleInverse (Beta.z₂ z ^ (2 * p.g))

theorem activeWeight_unit (p : Beta.Tuple) {d z : ℂ} (hd : d ≠ 0) : IsUnit (activeWeight p d z) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [activeWeight, Matrix.det_fin_two, isUnit_iff_ne_zero,
    zpow_ne_zero _ (Solves.z₂_ne_zero z), hd]

theorem spectatorWeight_unit (p : Beta.Tuple) {z : ℂ} (hs : Beta.sq z ≠ 0) :
    IsUnit (spectatorWeight p z) := by
  rw [spectatorWeight, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [isUnit_iff_ne_zero, hs, zpow_ne_zero _ (Solves.z₂_ne_zero z)]

theorem rawFrame_unit (p : Beta.Tuple) {m w d z : ℂ} {E : Mat}
    (hm : m ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (hE : IsUnit E) (hs : Beta.sq z ≠ 0) :
    IsUnit (rawFrame p m w d E z) := by
  exact ((hE.mul (embed02_unit ((scaledEdge_unit hm hw).mul (activeWeight_unit p hd)))).mul
    (spectatorWeight_unit p hs)).mul (decoupleInverse_unit (zpow_ne_zero _ (Solves.z₂_ne_zero z)))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
