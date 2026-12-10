module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Normal
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Exterior
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Tail

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology
open CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux
namespace Curve
variable {P : Parameters} (C : Curve P)

theorem negative_closedUpper_joined (hP : Admissible P) {p q : ℂ}
    (hp : 0 ≤ p.im ∧ C.lensPhase p < 0) (hq : 0 ≤ q.im ∧ C.lensPhase q < 0) :
    LipJoined {z : ℂ | 0 ≤ z.im ∧ C.lensPhase z < 0} p q := by
  obtain ⟨R, hR⟩ := C.lensPhase_lt_outside hP 0
  let H : ℝ := max R 0 + 1
  have hH : 0 < H := by dsimp [H]; linarith [le_max_right R 0]
  have hHR : R < H := by dsimp [H]; linarith [le_max_left R 0]
  have hjoin (w : ℂ) (hw : 0 ≤ w.im ∧ C.lensPhase w < 0) :
      LipJoined {z : ℂ | 0 ≤ z.im ∧ C.lensPhase z < 0} w ((H : ℂ) * Complex.I) := by
    obtain ⟨z, hz, hzR⟩ := exists_far_reachable (C.negative_reachable_unbounded hw) R
    have hfirst : LipJoined {z : ℂ | 0 ≤ z.im ∧ C.lensPhase z < 0} w z :=
      hz.mono (fun _ hh => ⟨hh.1, neg_pos.mp hh.2⟩)
    have hsecond := lipJoined_upper_exterior hH hHR hz.target.1 hzR
    exact hfirst.trans (hsecond.mono (fun z hz => ⟨hz.1, hR z hz.1 hz.2⟩))
  exact (hjoin p hp).trans (hjoin q hq).symm

end Curve
end CatalanCore.Uniform.Decay.Machine.RH
