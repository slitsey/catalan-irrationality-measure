module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FamilyHeightIntegralError
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PhysicalHalfHeight
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodePathSeparation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory
open CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem family_height_zero (t : NodeParameter)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve g239)
    (hCy : C.y=(familyPrepared t).y) (hEnds : C.toEnds=(familyPrepared t).ends) :
    height₀ C (familyData t).w<265.483*(4 : ℝ) := by
  have hw : 0<(familyData t).w.im := by linarith [familyData_im t]
  obtain ⟨η,hη,hn⟩ := nodePath_pole_separation (-2) (1/2) hw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : (-2 : ℝ)∈C.interval 1 := by
    change (-2 : ℝ)∈C.toEnds.interval 1
    rw [hEnds,familyPrepared_ends_endpoint]
    exact family_left_anchor t
  have hb : (1/2 : ℝ)∈C.interval 4 := by
    change (1/2 : ℝ)∈C.toEnds.interval 4
    rw [hEnds,familyPrepared_ends_endpoint]
    exact family_positive_endpoint t
  have hrow : C.rowBandPotential η ((-2 : ℝ) : ℂ)=0 :=
    row_anchor_zero g239_admissible C (Or.inl ha) (by norm_num) (by norm_num)
      (by simpa only [nodePath_zero] using (hn 0 (by norm_num)).1.le)
      (by simpa only [nodePath_zero] using (hn 0 (by norm_num)).2.le)
  have hcol : C.columnBandPotential η ((1/2 : ℝ) : ℂ)=0 := by
    change C.s₁<(1/2 : ℝ) ∧ (1/2 : ℝ)<C.s₂ at hb
    exact column_anchor_zero C (by norm_num) ⟨hb.1.le,hb.2.le⟩
      (by simpa only [nodePath_one] using (hn 1 (by norm_num)).1.le)
      (by simpa only [nodePath_one] using (hn 1 (by norm_num)).2.le)
  have hi0 : IntervalIntegrable (fun s => (nodePathDerivative (-2) (1/2) (familyData t).w s*
      (C.y 0 (nodePath (-2) (1/2) (familyData t).w s)-
       C.y 2 (nodePath (-2) (1/2) (familyData t).w s))).re) volume 0 (1/2) := by
    simpa only [hCy,heightPhysicalValue,Function.comp_def] using ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ)≤1/2)
      ((Complex.continuous_re.comp_continuousOn (heightPhysicalValue_continuous t 0)).mono (by intro s hs; exact ⟨hs.1,by linarith [hs.2]⟩))
  have hi3 : IntervalIntegrable (fun s => (nodePathDerivative (-2) (1/2) (familyData t).w s*
      (C.y 3 (nodePath (-2) (1/2) (familyData t).w s)-
       C.y 2 (nodePath (-2) (1/2) (familyData t).w s))).re) volume (1/2) 1 := by
    simpa only [hCy,heightPhysicalValue,Function.comp_def] using ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (1/2 : ℝ)≤1)
      ((Complex.continuous_re.comp_continuousOn (heightPhysicalValue_continuous t 3)).mono (by intro s hs; exact ⟨by linarith [hs.1],hs.2⟩))
  have hh := height₀_two_half_integrals g239_admissible C hη hw hn hrow hcol hi0 hi3
  have he : height₀ C (familyData t).w=(232 : ℝ)*
      ((∫ s in (0 : ℝ)..(1/2),(heightPhysicalValue t 0 s).re)+
       (∫ s in (1/2 : ℝ)..1,(heightPhysicalValue t 3 s).re)) := by
    simpa only [hCy,heightPhysicalValue,g239,Nat.cast_ofNat] using hh
  rw [he]
  have hbound := height_numeric_finish (family_height_physical_joint_integral t C hCy)
  norm_num at hbound ⊢
  exact hbound

#print axioms family_height_zero
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
