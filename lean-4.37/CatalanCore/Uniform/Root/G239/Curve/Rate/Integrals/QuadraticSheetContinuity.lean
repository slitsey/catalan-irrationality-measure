module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodeSheetDerivative
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEndpoint
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex Filter Topology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem quadratic_sheet_continuous {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (a b : ℝ) (w : ℂ) (hw : 0<w.im)
    (I J : Fin 9) (ha : a∈e.interval I) (hb : b∈e.interval J) (ha0 : a≠0) (hb0 : b≠0)
    (k : Fin 4) : ContinuousOn (fun s => y k (nodePath a b w s)) (Icc (0 : ℝ) 1) := by
  have hmap : MapsTo (nodePath a b w) (Icc (0 : ℝ) 1) {z : ℂ | 0≤z.im} := by
    intro s hs
    change 0≤(nodePath a b w s).im
    rw [nodePath_im]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw.le) hs.1) (sub_nonneg.mpr hs.2)
  intro s hs
  by_cases h0 : s=0
  · subst s
    have hc : ContinuousWithinAt (y k) {z : ℂ | 0≤z.im} (nodePath a b w 0) := by
      rw [nodePath_zero]
      exact hy.upper_continuousWithinAt I ha ha0 k
    exact hc.comp (continuous_nodePath a b w).continuousWithinAt hmap
  by_cases h1 : s=1
  · subst s
    have hc : ContinuousWithinAt (y k) {z : ℂ | 0≤z.im} (nodePath a b w 1) := by
      rw [nodePath_one]
      exact hy.upper_continuousWithinAt J hb hb0 k
    exact hc.comp (continuous_nodePath a b w).continuousWithinAt hmap
  have hi := nodePath_upper a b hw
    ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩
  have hop : IsOpen {z : ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (((hy.y_holo k).differentiableAt (hop.mem_nhds hi)).continuousAt.comp
    (continuous_nodePath a b w).continuousAt).continuousWithinAt

open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem family_quadratic_sheet_continuous (t : NodeParameter) (k : Fin 4) :
    ContinuousOn (fun s => (familyPrepared t).y k (nodePath (-2) (1/2) (familyData t).w s))
      (Icc (0 : ℝ) 1) := by
  have ha := family_left_anchor t
  have hb := family_positive_endpoint t
  rw [←familyPrepared_ends_endpoint t] at ha hb
  exact quadratic_sheet_continuous (familyPrepared t).sheets (-2) (1/2) (familyData t).w
    (by linarith [familyData_im t]) 1 4 ha hb (by norm_num) (by norm_num) k

#print axioms family_quadratic_sheet_continuous
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
