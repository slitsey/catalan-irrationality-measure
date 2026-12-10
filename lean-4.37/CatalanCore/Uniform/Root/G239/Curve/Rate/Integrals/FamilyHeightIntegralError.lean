module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FamilyHeightRootErrors
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCorrectedIntegral
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.RootIntegrandError
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.TwoHalfError
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightNumericFinish
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory
open CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def heightPhysicalValue (t : NodeParameter) (k : Fin 4) (s : ℝ) : ℂ :=
  nodePathDerivative (-2) (1/2) (familyData t).w s*
    ((familyPrepared t).y k (nodePath (-2) (1/2) (familyData t).w s)-
      (familyPrepared t).y 2 (nodePath (-2) (1/2) (familyData t).w s))

theorem heightPhysicalValue_continuous (t : NodeParameter) (k : Fin 4) :
    ContinuousOn (heightPhysicalValue t k) (Icc (0 : ℝ) 1) := by
  have hd : Continuous (nodePathDerivative (-2) (1/2) (familyData t).w) := by
    unfold nodePathDerivative
    fun_prop
  exact hd.continuousOn.mul ((family_quadratic_sheet_continuous t k).sub
    (family_quadratic_sheet_continuous t 2))

theorem family_height_physical_joint_integral (t : NodeParameter)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve g239) (hCy : C.y=(familyPrepared t).y) :
    (∫ s in (0 : ℝ)..(1/2),(heightPhysicalValue t 0 s).re)+
      (∫ s in (1/2 : ℝ)..1,(heightPhysicalValue t 3 s).re) ≤
      (heightIntegerBound : ℝ)/(unitScale : ℝ) := by
  let L : ℝ := (jetTotalBound heightDerivativeJet : ℝ)/(unitScale : ℝ)
  have hL : 0≤L := by dsimp [L]; positivity
  have hleft (s : ℝ) (hs : s∈Icc (0 : ℝ) (1/2)) :
      (heightPhysicalValue t 0 s).re-(heightLeftValue t s).re≤L*(1/10000000000)*(3/2-s) := by
    have hs' : s∈Icc (0 : ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
    have hroot := family_height_root_errors t C hCy s hs'
    have hn := root_integrand_difference_bound (familyData t).yw
      (nodeSheetQuotient ((familyPrepared t).y 0) (-2) (1/2) (familyData t).w s)
      ((familyPrepared t).y 2 (nodePath (-2) (1/2) (familyData t).w s))
      (heightCorrectedValue true heightZeroInput t s) (heightCorrectedValue false heightTwoInput t s)
      (nodePathDerivative (-2) (1/2) (familyData t).w s) (s-1/2) (1/10000000000) L
      (by norm_num) hL hroot.1 hroot.2.1 (height_path_derivative_bound t s hs')
    have hn' : ‖heightPhysicalValue t 0 s-heightLeftValue t s‖≤(|s-1/2|+1)*(1/10000000000)*L := by
      rw [heightPhysicalValue,family_quadratic_active_reconstruct t 0 (Or.inl rfl) s,heightLeftValue]
      exact hn
    have hr := (Complex.re_le_norm (heightPhysicalValue t 0 s-heightLeftValue t s)).trans hn'
    have ha : |s-1/2|=1/2-s := by rw [abs_of_nonpos (by linarith [hs.2])]; ring
    rw [ha] at hr
    simp only [Complex.sub_re] at hr
    nlinarith
  have hright (s : ℝ) (hs : s∈Icc (1/2 : ℝ) 1) :
      (heightPhysicalValue t 3 s).re-(heightRightValue t s).re≤L*(1/10000000000)*(1/2+s) := by
    have hs' : s∈Icc (0 : ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
    have hroot := family_height_root_errors t C hCy s hs'
    have hn := root_integrand_difference_bound (familyData t).yw
      (nodeSheetQuotient ((familyPrepared t).y 3) (-2) (1/2) (familyData t).w s)
      ((familyPrepared t).y 2 (nodePath (-2) (1/2) (familyData t).w s))
      (heightCorrectedValue true heightThreeInput t s) (heightCorrectedValue false heightTwoInput t s)
      (nodePathDerivative (-2) (1/2) (familyData t).w s) (s-1/2) (1/10000000000) L
      (by norm_num) hL hroot.2.2 hroot.2.1 (height_path_derivative_bound t s hs')
    have hn' : ‖heightPhysicalValue t 3 s-heightRightValue t s‖≤(|s-1/2|+1)*(1/10000000000)*L := by
      rw [heightPhysicalValue,family_quadratic_active_reconstruct t 3 (Or.inr rfl) s,heightRightValue]
      exact hn
    have hr := (Complex.re_le_norm (heightPhysicalValue t 3 s-heightRightValue t s)).trans hn'
    have ha : |s-1/2|=s-1/2 := abs_of_nonneg (by linarith [hs.1])
    rw [ha] at hr
    simp only [Complex.sub_re] at hr
    nlinarith
  have hI := two_half_integral_error (fun s => (heightPhysicalValue t 0 s).re)
    (fun s => (heightPhysicalValue t 3 s).re) (fun s => (heightLeftValue t s).re)
    (fun s => (heightRightValue t s).re) (L*(1/10000000000))
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      ((Complex.continuous_re.comp_continuousOn (heightPhysicalValue_continuous t 0)).mono (by intro s hs; exact ⟨hs.1,by linarith [hs.2]⟩)))
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      ((Complex.continuous_re.comp_continuousOn (heightPhysicalValue_continuous t 3)).mono (by intro s hs; exact ⟨by linarith [hs.1],hs.2⟩)))
    ((Complex.continuous_re.comp (height_values_continuous t).1).intervalIntegrable _ _)
    ((Complex.continuous_re.comp (height_values_continuous t).2).intervalIntegrable _ _) hleft hright
  have hJ := height_corrected_joint_integral t
  have hE := height_root_error_allowance
  have hs : 0<(unitScale : ℝ) := by exact_mod_cast unitScale_pos
  have hb : (heightIntegerBound : ℝ)/(unitScale : ℝ)=
      (joinedHalfUpper unitBases 2048 unitScale heightLeftJet heightRightJet : ℝ)/(unitScale : ℝ)+
      (heightRootError : ℝ)/(unitScale : ℝ) := by
    simp only [heightIntegerBound,Int.cast_add,Int.cast_natCast,add_div]
  rw [hb]
  dsimp only [L] at hI
  linarith

#print axioms family_height_physical_joint_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
