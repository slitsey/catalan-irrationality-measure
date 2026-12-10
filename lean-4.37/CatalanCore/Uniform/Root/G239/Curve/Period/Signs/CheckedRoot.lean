module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.UnitMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateCoefficients
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RootCorrection
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.PhysicalSheet
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.AnchorSound
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.BulkCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.FamilyAnchor
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric RateIntegrals Arithmetic Unit PeriodContinuity
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem unit_scale_pos : 0<unitScale := by
  norm_num [unitScale]

theorem checked_family_root (t : NodeParameter) (delta : ℤ) (coords : List ℤ) (direction : ℤ)
    (hparam : t.val=((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (direction : ℝ)*(delta : ℝ)/(nodeListScale : ℝ))
    (hfirst : coords.getD 0 0=nodeListCentre[0]!+direction*delta)
    (hcoeff : candidateCheck nodeListScale delta nodeListCentre
      affineFamilySlopeIntegers coords direction 10000000000000000=true)
    (u j : Kernel.Poly) (hub : u.bits=0) (hjb : j.bits=0)
    (hcheck : checkedInput coords u j=true) :
    ∃ f : unitInterval → ℂ, Continuous f ∧
      (∀ s : unitInterval, (familyData t).G (f s) (highPath s)=0) ∧
      (∀ s : unitInterval, ‖f s-seedTime unitScale u s‖≤1/20000000000) ∧
      (∀ (s : unitInterval) (z : ℂ), (familyData t).G z (highPath s)=0 →
        ‖z-seedTime unitScale u s‖≤1/10000000000 → z=f s) := by
  have hh : unitCheck unitBases 1024 unitNormalized coords unitPath u j unitThresholds=true ∧
      u.integerMass≤3*unitScale ∧ j.integerMass≤3*unitScale := by
    simpa only [checkedInput,Bool.and_eq_true,decide_eq_true_eq] using hcheck
  have hv := unitCheck_spec unitBases 1024 unitNormalized coords unitPath u j unitThresholds hh.1
  have hd : 0<unitBases.d := unit_scale_pos
  have hq := root_time_checked_bounds unitBases 1024 unitScale (by decide) (by decide) (by decide)
    hd rfl rfl (by norm_num) unitNormalized coords unitPath u j hub hjb
    unit_normalized_rep unit_path_rep unitThresholds hh.1
  have hc := family_candidate_coefficients t delta coords direction hparam hfirst hcoeff
  rw [← unit_scale_eq] at hc
  apply uniform_physical_root unitBases rfl (familyData t)
    (coefficientCandidate CatalanCore.GNV.g239 unitScale coords)
    (seedTime unitScale u) (seedTime unitScale j)
    (seedTime_continuous _ _) (seedTime_continuous _ _) hc.1 hc.2 g239_a3_bound g239_beta_bound
  · exact fun s hs => seedTime_norm_bound unitBases 1024 unitScale rfl rfl unit_scale_pos u hub
      (by norm_num) hv.1 hh.2.1 hs
  · exact fun s hs => seedTime_norm_bound unitBases 1024 unitScale rfl rfl unit_scale_pos j hjb
      (by norm_num) hv.2.1 hh.2.2 hs
  · simpa only [unitThresholds,Nat.cast_one,Nat.cast_ofNat,div_one] using hq

theorem checked_family_sheet (t : NodeParameter) (delta : ℤ) (coords : List ℤ) (direction : ℤ)
    (hparam : t.val=((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (direction : ℝ)*(delta : ℝ)/(nodeListScale : ℝ))
    (hfirst : coords.getD 0 0=nodeListCentre[0]!+direction*delta)
    (hcoeff : candidateCheck nodeListScale delta nodeListCentre
      affineFamilySlopeIntegers coords direction 10000000000000000=true)
    (u j : Kernel.Poly) (hub : u.bits=0) (hjb : j.bits=0)
    (hcheck : checkedInput coords u j=true) (positive : Bool)
    (hanchor : anchorCheck unitScale u positive 1 100=true) :
    ∀ s∈Icc (0 : ℝ) 1,
      ‖(familyPrepared t).y (if positive then 2 else 0) (highPath s)-seedTime unitScale u s‖≤1/20000000000 := by
  obtain ⟨f,hf,hz,he,hu⟩ := checked_family_root t delta coords direction hparam hfirst hcoeff u j hub hjb hcheck
  have hm := hcheck
  simp only [checkedInput,Bool.and_eq_true] at hm
  have hv := (unitCheck_spec unitBases 1024 unitNormalized coords unitPath u j unitThresholds hm.1).1
  apply corrected_root_sheet_bound (familyPrepared t)
    (by rw [familyPrepared_ends]; exact familyEnds_left_row_point t)
    (by rw [familyPrepared_ends]; exact familyEnds_right_row_point t)
    (seedTime unitScale u) (seedTime_continuous _ _) f hf
  · simpa only [familyPrepared_data] using hz
  · exact he
  · simpa only [familyPrepared_data] using hu
  · simpa only [Nat.cast_one,Nat.cast_ofNat] using
      anchorCheck_sound unitScale u positive 1 100 hv hanchor
#print axioms checked_family_root
#print axioms checked_family_sheet
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
