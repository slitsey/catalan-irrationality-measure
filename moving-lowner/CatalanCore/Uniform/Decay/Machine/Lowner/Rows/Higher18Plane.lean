module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Reweight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.HigherGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists
public import CatalanCore.Uniform.Root.ClassDHigherPlanes
public import CatalanCore.Uniform.Root.ClassDRow18Measure
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/-- One curve proves the decay at every weight of the plane. -/
theorem plane2_decay (T : ℚ) (hT : T ≠ 0) {rate rho : ℝ} (P : SolvingCurve row18Design rate rho) :
    HasScaledDecayD (classDPositiveFamily (plane2HigherCarrier T))
      (plane2HigherCarrier T).nativeScale 2 rate rho := by
  refine decay_of_reweight (zeta3Pi2PlaneArm 1).terms (zeta3Pi2PlaneArm T).terms
    (zeta3Pi2PlaneArm 1).modes (zeta3Pi2PlaneArm 1).stride (zeta3Pi2PlaneArm 1).depth
    (plane2Higher_covers 1) (plane2Higher_covers T) (plane2Higher_lattice 1) (plane2Higher_lattice T)
    (fun t => if t.1 = 1/2 then -T else if t.2.1 = 1 then T else -1) ?_ ?_ P
  · intro f
    change ((zeta3Pi2PlaneArm 1).collectedTerms.map _).sum = ((zeta3Pi2PlaneArm T).collectedTerms.map _).sum
    rw [plane2Terms 1 one_ne_zero, plane2Terms T hT]
    norm_num
  · intro f
    change ((zeta3Pi2PlaneArm 1).collectedTerms.map _).sum = ((zeta3Pi2PlaneArm T).collectedTerms.map _).sum
    rw [plane2Terms 1 one_ne_zero, plane2Terms T hT]
    norm_num

theorem row18_plane_of_curve (P : SolvingCurve row18Design 3.683006 7.34852) (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(149.965 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  have hT : (6 * b / a : ℚ) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hb) ha
  have haR : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
  have hv : (-(3340245769065075670709369388368557852079593554531266449152354289 /
      919163973045583482439029441996780321784749821696053457203056000) : ℝ) ≤
      classDRow18KernelValue.eval := by
    norm_num [classDRow18KernelValue, ClosedExpr.eval, ClosedExpr.evalTerms, Rat.divInt]
  have hGap : 0 < (3.683006 : ℝ) + classDRow18KernelValue.eval := by linarith
  refine measure_of_equal_content (zeta3Pi2PlaneArm (6 * b / a)) (zeta3Pi2PlaneArm 1)
    (plane2Higher_covers _) (plane2Higher_covers 1) (plane2Higher_lattice _)
    (by rw [plane2Higher_degree]; split_ifs <;> norm_num)
    (by rw [plane2Higher_degree]; split_ifs <;> norm_num [zeta3Pi2PlaneArm])
    classDRow18_kernel (zeta3Pi2Plane_closed_template_value_uniform _ hT)
    (plane2_decay _ hT P) (c := -2 / a) (div_ne_zero (by norm_num) ha) ?_ hGap (by norm_num) ?_
  · refine (plane2_centre _ hT).trans ?_
    push_cast
    field_simp
    ring
  · apply (div_lt_iff₀ hGap).mpr
    linarith

theorem row18_plane_of_numbers (n : Numbers row18Design)
    (hRate : Banded.Root.RateCheck n 3.683006 7.34852) : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 →
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(149.965 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| :=
  row18_plane_of_curve (Banded.Root.solvingCurve_of_charge n
    (Banded.Root.charge_of_real n (Banded.Root.selectPair n)
      (Banded.Root.realData n (Banded.Root.selectPair n))) 3.683006 7.34852 hRate)

#print axioms row18_plane_of_numbers
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
