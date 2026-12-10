module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Monomial
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PrimitiveDisc
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def ordinaryModel (P : Parameters) (I : Fin 9) (κ t : ℂ) (o : Offset P)
    (parity : Fin 2) (z : ℂ) : Mat :=
  if 0 ≤ z.im then 1 else (monomial (weights P o parity κ t) I z)⁻¹

theorem twoFaces_analyticAt {A B : ℂ → Mat} {z : ℂ} (hz : z.im ≠ 0)
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => if 0 ≤ w.im then A w else B w) z := by
  rcases lt_or_gt_of_ne hz with hn | hp
  · apply hB.congr
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hn] with w hw
    simp only [not_le.mpr hw,ite_false]
  · apply hA.congr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp] with w hw
    simp only [hw.le,ite_true]

theorem ordinaryModel_unit (P : Parameters) (I : Fin 9) (κ t : ℂ) (o : Offset P)
    (parity : Fin 2) (z : ℂ) (hw : ∀ a, weights P o parity κ t I a z ≠ 0) :
    IsUnit (ordinaryModel P I κ t o parity z) := by
  unfold ordinaryModel
  split_ifs
  · exact isUnit_one
  · exact Matrix.isUnit_nonsing_inv_iff.mpr (monomial_unit _ I z hw)

theorem ordinaryModel_analyticAt (P : Parameters) (I : Fin 9) (κ t : ℂ) (o : Offset P)
    (parity : Fin 2) {z : ℂ} (hz : z.im ≠ 0)
    (hw : ∀ a, AnalyticAt ℂ (weights P o parity κ t I a) z ∧ weights P o parity κ t I a z ≠ 0) :
    AnalyticAt ℂ (ordinaryModel P I κ t o parity) z := by
  unfold ordinaryModel
  exact twoFaces_analyticAt hz analyticAt_const
    (analyticAt_matrix_inv (monomial_analyticAt _ I z (fun a => (hw a).1))
      (monomial_unit _ I z (fun a => (hw a).2)))

set_option maxHeartbeats 600000 in
theorem interval_unique (e : Ends) {I J : Fin 9} {x : ℝ}
    (hI : x ∈ e.interval I) (hJ : x ∈ e.interval J) : I = J := by
  rcases e.order with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  fin_cases I <;> fin_cases J <;> simp_all [Ends.interval] <;> linarith

theorem ordinaryModel_jump {P : Parameters} (C : Curve P) (I : Fin 9) (U : Set ℂ)
    (hU : IsOpen U) (hUI : ∀ z ∈ U, z.re ∈ C.interval I)
    (κ t : ℂ) (o : Offset P) (parity : Fin 2)
    (hw : ∀ z ∈ U, ∀ a, weights P o parity κ t I a z ≠ 0)
    (J : Fin 9) (x : ℝ) (hx : x ∈ C.interval J) (hxU : (x : ℂ) ∈ U) (r a : Fin 4) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → ordinaryModel P I κ t o parity z r a = F z) ∧
      (z.im < 0 → ordinaryModel P I κ t o parity z r (Ends.sheet J a)*weights P o parity κ t J a z = F z) := by
  have hIJ : I = J := interval_unique C.toEnds (by simpa using hUI x hxU) hx
  subst J
  refine ⟨fun _ => (1 : Mat) r a,analyticAt_const,?_⟩
  filter_upwards [hU.mem_nhds hxU] with z hz
  constructor
  · intro him
    simp only [ordinaryModel,him.le,ite_true]
  · intro him
    have hh := congrArg (fun A : Mat => A r a)
      (Matrix.nonsing_inv_mul (monomial (weights P o parity κ t) I z)
        ((Matrix.isUnit_iff_isUnit_det _).mp (monomial_unit _ I z (hw z hz))))
    simpa only [ordinaryModel,not_le.mpr him,ite_false,mul_monomial] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
