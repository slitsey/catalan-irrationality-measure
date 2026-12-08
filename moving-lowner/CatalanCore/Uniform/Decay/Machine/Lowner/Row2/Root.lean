module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Frame
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Bridge

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root
open MeasureTheory Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD

/-- A solving machine curve with its allowed contour and four-decimal rate.
The energy theorem needs no particular representation of its field u. -/
structure PilotCurve (D : ClassDRationalDesign) where
  C : Curve (ep D)
  x : ℝ
  frame : C.pt = resolve D x
  allowed : AllowedContour D C.pt (C.Γ 0)
  solves : C.Solves (80129/10000) 1 (countError D)
  rate : (40135/10000 : ℝ) ≤ C.D

theorem PilotCurve.scaledDecay {D : ClassDRationalDesign} (P : PilotCurve D) :
    HasScaledDecayD D.familyOf D.toClassDDesign.nativeScale 2 (40135/10000) (80129/10000) :=
  curve_scaledDecay D P.C P.x (80129/10000) (40135/10000) P.frame P.allowed P.solves P.rate

/-- Row 2 at shift one third: only the analytic charge-curve witness remains. -/
theorem third_measure_of_curve
    (hcurve : Nonempty (PilotCurve (design (1/3) (Or.inl rfl)))) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(8.649 : ℝ)) < |(CatalanFrames.P6.chi3L2 + Real.pi^2/9) - (p : ℝ)/q| := by
  obtain ⟨C⟩ := hcurve
  exact classDRow2Third_measure (scaledDecay_positive _ C.scaledDecay)

/-- Row 2 at shift two thirds: the same assembly and constants. -/
theorem twoThirds_measure_of_curve
    (hcurve : Nonempty (PilotCurve (design (2/3) (Or.inr rfl)))) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(8.649 : ℝ)) < |(CatalanFrames.P6.chi3L2 - Real.pi^2/9) - (p : ℝ)/q| := by
  obtain ⟨C⟩ := hcurve
  exact classDRow2TwoThirds_measure (scaledDecay_positive _ C.scaledDecay)


#print axioms CatalanCore.Uniform.Decay.Machine.root
#print axioms CatalanCore.Uniform.Decay.Machine.gas_decay
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.determinant_le_gas
#print axioms CatalanCore.Uniform.ClassD.classDRow2Third_measure
#print axioms CatalanCore.Uniform.ClassD.classDRow2TwoThirds_measure
#print axioms PilotCurve.scaledDecay
#print axioms third_measure_of_curve
#print axioms twoThirds_measure_of_curve
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root



