module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PhysicalIntervalIntegrals
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodePath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

theorem height₀_two_half_integrals {P : Parameters} (hP : Admissible P)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P)
    {a b η : ℝ} {w : ℂ} (hη : 0<η) (hw : 0<w.im)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, η<‖nodePath a b w s‖ ∧ η<‖nodePath a b w s-1‖)
    (hr : C.rowBandPotential η a=0) (hc : C.columnBandPotential η b=0)
    (hleft : IntervalIntegrable (fun s => (nodePathDerivative a b w s *
      (C.y 0 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re) volume 0 (1/2))
    (hright : IntervalIntegrable (fun s => (nodePathDerivative a b w s *
      (C.y 3 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re) volume (1/2) 1) :
    height₀ C w = (P.n0 : ℝ)*
      ((∫ s in (0 : ℝ)..(1/2), (nodePathDerivative a b w s *
        (C.y 0 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re)+
       (∫ s in (1/2 : ℝ)..1, (nodePathDerivative a b w s *
        (C.y 3 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re)) := by
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, 0≤(nodePath a b w s).im := by
    intro s hs
    rw [nodePath_im]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hw)) hs.1) (sub_nonneg.mpr hs.2)
  have hL := row_potential_interval_integral C hη 0 (1/2) (by norm_num)
    (nodePath a b w) (nodePathDerivative a b w) (continuous_nodePath a b w).continuousOn
    (fun s hs => hu s ⟨hs.1,by linarith [hs.2]⟩)
    (fun s hs => nodePath_upper a b hw ⟨hs.1,by linarith [hs.2]⟩)
    (fun s _ => nodePath_hasDerivAt a b w s)
    (fun s hs => hn s ⟨le_of_lt hs.1,by linarith [hs.2]⟩) hleft
  have hneg : IntervalIntegrable (fun s => (nodePathDerivative a b w s *
      (C.y 2 (nodePath a b w s)-C.y 3 (nodePath a b w s))).re) volume (1/2) 1 := by
    convert hright.neg using 1
    ext s
    simp only [Pi.neg_apply]
    rw [←Complex.neg_re]
    congr 1
    ring
  have hR := column_potential_interval_integral C hη (1/2) 1 (by norm_num)
    (nodePath a b w) (nodePathDerivative a b w) (continuous_nodePath a b w).continuousOn
    (fun s hs => hu s ⟨by linarith [hs.1],hs.2⟩)
    (fun s hs => nodePath_upper a b hw ⟨by linarith [hs.1],hs.2⟩)
    (fun s _ => nodePath_hasDerivAt a b w s)
    (fun s hs => hn s ⟨by linarith [hs.1],le_of_lt hs.2⟩) hneg
  simp only [nodePath_half,nodePath_zero,nodePath_one,hr,hc,sub_zero,zero_sub] at hL hR
  have hsum : (∫ s in (1/2 : ℝ)..1, (nodePathDerivative a b w s *
      (C.y 3 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re) = C.columnBandPotential η w := by
    have he : (fun s => (nodePathDerivative a b w s *
        (C.y 2 (nodePath a b w s)-C.y 3 (nodePath a b w s))).re) =
      -(fun s => (nodePathDerivative a b w s *
        (C.y 3 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re) := by
      ext s
      simp only [Pi.neg_apply]
      rw [←Complex.neg_re]
      congr 1
      ring
    rw [he] at hR
    have hlin := intervalIntegral.integral_neg (a := (1/2 : ℝ)) (b := 1) (μ := volume)
      (f := fun s => (nodePathDerivative a b w s *
        (C.y 3 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re)
    have hR' : -(∫ s in (1/2 : ℝ)..1, (nodePathDerivative a b w s *
        (C.y 3 (nodePath a b w s)-C.y 2 (nodePath a b w s))).re) = -C.columnBandPotential η w :=
      hlin.symm.trans hR
    linarith

  rw [height₀_from_potentials hP C (le_of_lt hw)
    (le_of_lt (by simpa only [nodePath_half] using (hn (1/2) (by norm_num)).1))
    (le_of_lt (by simpa only [nodePath_half] using (hn (1/2) (by norm_num)).2)),hL,hsum]

#print axioms height₀_two_half_integrals
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
