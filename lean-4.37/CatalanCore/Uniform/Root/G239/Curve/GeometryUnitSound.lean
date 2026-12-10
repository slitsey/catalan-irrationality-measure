module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryUnitBinding
public import CatalanCore.Uniform.Root.G239.Curve.ListGradient
public import CatalanCore.Uniform.Root.G239.Curve.BasisMass
public import CatalanCore.Uniform.Root.G239.Curve.BasisVariation
public import CatalanCore.Uniform.Root.G239.Curve.DensePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.FiniteList

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.Uniform.Root.G239.Curve

open ListPolynomial IntegerSystem

noncomputable def geometryUnitCentreCoordinate (j : Fin 4) : ℝ :=
  (geometryUnitCentre[j.val]! : ℝ)/(geometryUnitScale : ℝ)
def geometryUnitRadius (j : Fin 4) : ℤ := ([4,4,2,2] : List ℤ)[j.val]!
def geometryUnitWeight (j : Fin 4) : ℕ := ([1,5,5,5] : List ℕ)[j.val]!
def geometryUnitGradientBound : Fin 4 → Bounds :=
  ![geometryUnitBound1,geometryUnitBound2,geometryUnitBound3,geometryUnitBound4]
def geometryUnitGradientMass : Fin 4 → ℤ :=
  ![geometryUnitMass1,geometryUnitMass2,geometryUnitMass3,geometryUnitMass4]
def geometryUnitGradientRow : Fin 4 → List ℤ :=
  ![geometryUnitRow1,geometryUnitRow2,geometryUnitRow3,geometryUnitRow4]

theorem geometryUnit_basis :
    List.Forall₂ (fun es lm => basisCheck es lm.1 lm.2 4 5 6
      (powerTable geometryUnitCentre 6) (powerTable [4,4,2,2] 6)
      ((List.range 6).map (fun k => geometryUnitScale^k)) [1,5,5,5]=true)
      geometryUnitBasis (List.zip geometryUnitLower geometryUnitBasisMass) := by
  obtain ⟨hS,hd,hC,hB,hL,hM,hPC,hPR,hPS,hAll⟩ := of_decide_eq_true geometryUnitShared_checked
  have hp : ((List.range 6).map (fun k => geometryUnitScale^k))=geometryUnitScalePowers := by
    change [((List.range 6).map (fun k => geometryUnitScale^k))]=[geometryUnitScalePowers] at hPS
    exact List.cons.inj hPS |>.1
  rw [hPC,hPR,hp]
  apply List.forall₂_iff_zip.mpr
  refine ⟨?_,?_⟩
  · rw [List.length_zip,hB,hL,hM,min_self]
  · intro es lm hm
    exact List.all_eq_true.mp hAll (es,lm) hm

theorem geometryUnit_centre_ofFn :
    geometryUnitCentre.map (fun (c : ℤ) => (c : ℝ)/(geometryUnitScale : ℝ))=
      List.ofFn geometryUnitCentreCoordinate := by
  have hC : geometryUnitCentre.length=4 := (of_decide_eq_true geometryUnitShared_checked).2.2.1
  rw [← IntegerSystem.ofFn_getElemBang geometryUnitCentre hC,List.map_ofFn]
  rfl

theorem geometryUnit_centre_bounds (a : List ℤ) :
    ((denseBounds a geometryUnitLower).1 : ℝ)/(geometryUnitScale : ℝ) ≤
      value (densePolynomial a geometryUnitBasis) (List.ofFn geometryUnitCentreCoordinate) ∧
    value (densePolynomial a geometryUnitBasis) (List.ofFn geometryUnitCentreCoordinate) ≤
      ((denseBounds a geometryUnitLower).2 : ℝ)/(geometryUnitScale : ℝ) := by
  obtain ⟨hS,hd,hC,hB,hL,hM,hPC,hPR,hPS,hAll⟩ := of_decide_eq_true geometryUnitShared_checked
  have hh := basisTable_centre geometryUnitBasis geometryUnitLower geometryUnitBasisMass
    4 5 6 geometryUnitCentre [4,4,2,2] [1,5,5,5] geometryUnitScale hS (by decide)
    hC rfl (hL.trans hM.symm) geometryUnit_basis
  rw [geometryUnit_centre_ofFn] at hh
  rw [densePolynomial_value]
  exact denseBounds_scaled a geometryUnitLower _ _ (by exact_mod_cast hS) hh

theorem geometryUnit_mass :
    List.Forall₂ (fun es m => es.length=4 ∧
      m=(weightedDegree es (List.ofFn geometryUnitWeight) : ℤ)*
        integerMonomial es (List.ofFn geometryUnitRadius)) geometryUnitBasis geometryUnitBasisMass := by
  obtain ⟨hS,hd,hC,hB,hL,hM,hPC,hPR,hPS,hAll⟩ := of_decide_eq_true geometryUnitShared_checked
  exact basisTable_mass geometryUnitBasis geometryUnitLower geometryUnitBasisMass
    4 5 6 geometryUnitCentre [4,4,2,2] [1,5,5,5] geometryUnitScale hS (by decide)
    hC rfl (hL.trans hM.symm) geometryUnit_basis

theorem geometryUnit_positive (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometryUnitSource (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  have hlen : ∀ t∈geometryUnitSource, t.2.length=4 := by
    rw [← geometryUnitSource_checked]
    exact densePolynomial_lengths _ _ _ (forall_left_of_forall2 geometryUnit_mass _ (fun _ _ h => h.1))
  have hb : ∀ j, denseBounds (geometryUnitGradientRow j) geometryUnitLower=geometryUnitGradientBound j ∧
      denseMass (geometryUnitGradientRow j) geometryUnitBasisMass=geometryUnitGradientMass j := by
    intro j
    fin_cases j
    · exact geometryUnitRow1_checked.2
    · exact geometryUnitRow2_checked.2
    · exact geometryUnitRow3_checked.2
    · exact geometryUnitRow4_checked.2
  have hder : ∀ j, derivative geometryUnitSource j.val=
      densePolynomial (geometryUnitGradientRow j) geometryUnitBasis := by
    intro j
    fin_cases j
    · exact geometryUnitDerivative0_checked
    · exact geometryUnitDerivative1_checked
    · exact geometryUnitDerivative2_checked
    · exact geometryUnitDerivative3_checked
  apply gradient_sign geometryUnitSource geometryUnitCentreCoordinate x
    geometryUnitScale geometryUnitDelta true geometryUnitBound0 geometryUnitWeight
    geometryUnitGradientBound geometryUnitGradientMass hS hd hlen hxc
  · have hh := geometryUnit_centre_bounds geometryUnitRow0
    rw [geometryUnitSource_checked,geometryUnitRow0_checked.2.1] at hh
    simpa only [liftBounds,CatalanCore.Uniform.Decay.CurveSign.RatInterval.Contains,
      Rat.cast_div,Rat.cast_intCast] using hh
  · intro j
    have hh := geometryUnit_centre_bounds (geometryUnitGradientRow j)
    rw [← hder j,(hb j).1] at hh
    simpa only [liftBounds,CatalanCore.Uniform.Decay.CurveSign.RatInterval.Contains,
      Rat.cast_div,Rat.cast_intCast] using hh
  · intro s hs j
    rw [hder j,← (hb j).2]
    apply densePolynomial_variation _ _ _ _ geometryUnitCentreCoordinate
      geometryUnitRadius geometryUnitWeight _ hR
      (div_nonneg (by exact_mod_cast hd) (by exact_mod_cast hS.le)) (hx s hs) hc
      (fun k => ?_) geometryUnit_mass
    simpa only [Real.norm_eq_abs] using lineMap_box_deviation
      geometryUnitCentreCoordinate x (fun k => (geometryUnitWeight k : ℝ))
      ((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))
      (div_nonneg (by exact_mod_cast hd) (by exact_mod_cast hS.le))
      (fun k => Nat.cast_nonneg _) hxc s hs k
  · exact geometryUnitSign_checked

#print axioms geometryUnit_positive

end CatalanCore.Uniform.Root.G239.Curve
