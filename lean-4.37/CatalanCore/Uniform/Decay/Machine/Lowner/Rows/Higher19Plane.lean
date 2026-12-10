module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Reweight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.HigherGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists
public import CatalanCore.Uniform.Root.ClassDHigherPlanes
public import CatalanCore.Uniform.Root.ClassDRow19Measure
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/-- One curve proves the decay at every weight of the plane. -/
theorem plane3_decay (T : ℚ) {rate rho : ℝ} (P : SolvingCurve row19Design rate rho) :
    HasScaledDecayD (classDPositiveFamily (plane3HigherCarrier T))
      (plane3HigherCarrier T).nativeScale 2 rate rho := by
  refine decay_of_reweight (zeta3Pi4PlaneArm 1).terms (zeta3Pi4PlaneArm T).terms
    (zeta3Pi4PlaneArm 1).modes (zeta3Pi4PlaneArm 1).stride (zeta3Pi4PlaneArm 1).depth
    (plane3Higher_covers 1) (plane3Higher_covers T) (plane3Higher_lattice 1) (plane3Higher_lattice T)
    (fun t => if t.2.1 = 2 then -T else 2) ?_ ?_ P
  · intro f
    change ((zeta3Pi4PlaneArm 1).collectedTerms.map _).sum = ((zeta3Pi4PlaneArm T).collectedTerms.map _).sum
    rw [plane3Terms 1, plane3Terms T]
    by_cases h : T = 0 <;> norm_num [h]
  · intro f
    change ((zeta3Pi4PlaneArm 1).collectedTerms.map _).sum = ((zeta3Pi4PlaneArm T).collectedTerms.map _).sum
    rw [plane3Terms 1, plane3Terms T]
    by_cases h : T = 0 <;> norm_num [h]

theorem row19_plane_of_curve (P : SolvingCurve row19Design 3.658698 7.38254) (a b : ℚ) (hb : b ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(53.661 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 4) - (p : ℝ) / q| := by
  have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
  have hv : classDRow19KernelValue.eval =
      -(4034910125364848141203428894081446893664693123921067156944396209 /
        1145916626528697881655357420192719252107281908913847904640000000 : ℝ) := by
    norm_num [classDRow19KernelValue, ClosedExpr.eval, ClosedExpr.evalTerms, Rat.divInt]
  have hGap : 0 < (3.658698 : ℝ) + classDRow19KernelValue.eval := by rw [hv]; norm_num
  refine measure_of_equal_content (zeta3Pi4PlaneArm (-a / (30 * b))) (zeta3Pi4PlaneArm 1)
    (plane3Higher_covers _) (plane3Higher_covers 1) (plane3Higher_lattice _)
    (by rw [plane3Higher_degree]; norm_num)
    (by rw [plane3Higher_degree]; norm_num [zeta3Pi4PlaneArm])
    classDRow19_kernel (zeta3Pi4Plane_closed_template_value_uniform _)
    (plane3_decay _ P) (c := 1 / (15 * b))
    (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hb)) ?_ hGap (by norm_num) ?_
  · refine (plane3_centre _).trans ?_
    push_cast
    field_simp
    ring
  · rw [hv, div_lt_iff₀ (by norm_num)]
    norm_num

theorem row19_plane_of_numbers (n : Numbers row19Design)
    (hRate : Banded.Root.RateCheck n 3.658698 7.38254) : ∀ a b : ℚ, b ≠ 0 →
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(53.661 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 4) - (p : ℝ) / q| :=
  row19_plane_of_curve (Banded.Root.solvingCurve_of_charge n
    (Banded.Root.charge_of_real n (Banded.Root.selectPair n)
      (Banded.Root.realData n (Banded.Root.selectPair n))) 3.658698 7.38254 hRate)

#print axioms row19_plane_of_numbers
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
