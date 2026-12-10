module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryUnitSound
public import CatalanCore.Uniform.Root.G239.Curve.NodeDomain

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

def geometryNodeIndex (j : Fin 4) : Fin 10 := ⟨j.val,by omega⟩

theorem geometryCentre_eq (j : Fin 4) :
    geometryUnitCentreCoordinate j=nodeCentreCoordinate (geometryNodeIndex j) := by
  fin_cases j <;> rfl

theorem geometryRadius_eq (j : Fin 4) :
    geometryUnitRadius j=nodeRadiusBound (geometryNodeIndex j) := by
  fin_cases j <;> rfl

theorem geometryWeight_eq (j : Fin 4) :
    geometryUnitWeight j=nodeWeight (geometryNodeIndex j) := by
  fin_cases j <;> rfl

theorem geometryScale_eq : geometryUnitScale=nodeListScale := rfl
theorem geometryDelta_eq : geometryUnitDelta=nodeListDelta := rfl

theorem geometryCentre_bound (j : Fin 4) :
    ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ) := by
  rw [geometryCentre_eq,geometryRadius_eq]
  exact nodeCentre_bound _

theorem geometryCentre_margin (j : Fin 4) :
    ‖geometryUnitCentreCoordinate j‖+(geometryUnitWeight j : ℝ)*
      ((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))≤(geometryUnitRadius j : ℝ) := by
  rw [geometryCentre_eq,geometryRadius_eq,geometryWeight_eq,geometryScale_eq,geometryDelta_eq]
  exact nodeCentre_margin _

theorem geometryLine_bound (x : Fin 4 → ℝ)
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ)))
    (s : ℝ) (hs : s∈Set.Icc (0 : ℝ) 1) (j : Fin 4) :
    ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hh := lineMap_box_deviation geometryUnitCentreCoordinate x (fun k => (geometryUnitWeight k : ℝ))
    ((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))
    (div_nonneg (by exact_mod_cast hd) (by exact_mod_cast hS.le))
    (fun k => Nat.cast_nonneg _) hxc s hs j
  have ht : ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j-geometryUnitCentreCoordinate j‖+
        ‖geometryUnitCentreCoordinate j‖ := by
    simpa using norm_add_le
      (AffineMap.lineMap geometryUnitCentreCoordinate x s j-geometryUnitCentreCoordinate j)
      (geometryUnitCentreCoordinate j)
  rw [Real.norm_eq_abs] at ht
  simp only [Real.norm_eq_abs] at *
  have hm := geometryCentre_margin j
  simp only [Real.norm_eq_abs] at hm
  linarith

theorem geometryPacked_deviation (t : ℝ) (x : Fin 9 → ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ))
    (hx : x∈nodeIntegerCertificate.carrier) (j : Fin 4) :
    |(Fin.cons t x : Fin 10 → ℝ) (geometryNodeIndex j)-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ)) := by
  rw [geometryCentre_eq,geometryWeight_eq,geometryScale_eq,geometryDelta_eq]
  simpa only [Real.norm_eq_abs] using nodePacked_deviation t x ht hx (geometryNodeIndex j)

#print axioms geometryPacked_deviation
#print axioms geometryLine_bound

end CatalanCore.Uniform.Root.G239.Curve
