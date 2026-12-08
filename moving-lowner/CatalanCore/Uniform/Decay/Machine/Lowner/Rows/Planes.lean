module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Types
public import CatalanCore.Uniform.Root.ClassDRow6Measure
public import CatalanCore.Uniform.Root.ClassDRow10Measure
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineClassDCarrier
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePlaneDescriptors
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6

noncomputable abbrev row6Design (s T : ℚ) (hs : s=1/3 ∨ s=2/3) (hT : T≠0) (hT1 : T≠-1) : ClassDRationalDesign :=
  orderOneDesign ((chiThreeAffinePlane s).specialize T)
    (chiThreeAffinePlane_carrierData s T hs ((chiThreeAffinePlane_preservesSupport s T hs).mpr ⟨hT,hT1⟩))

noncomputable abbrev row10Design (a : ℕ) (T : ℚ) (ha : 1≤a) (hb : a≤4) (hT : T≠0) (hT1 : T≠-1) : ClassDRationalDesign :=
  orderOneDesign ((trigammaFifthsAffinePlane a).specialize T)
    (trigammaFifthsAffinePlane_carrierData a T ha hb ((trigammaFifthsAffinePlane_preservesSupport a T ha hb).mpr ⟨hT,hT1⟩))

theorem row6_measure_of_curve (s T : ℚ) (hs : s=1/3 ∨ s=2/3) (hT : T≠0) (hT1 : T≠-1)
    (P : SolvingCurve (row6Design s T hs hT hT1) 3.894529 7.0904) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q:ℝ)^(-(16.720:ℝ)) < |(chi3L2 + (if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2)-(p:ℝ)/q| := by
  exact classDRow6_measure s T hs hT hT1 P.positiveDecay

theorem row10_measure_of_curve (a : ℕ) (T : ℚ) (ha : 1≤a) (hb : a≤4) (hT : T≠0) (hT1 : T≠-1)
    (P : SolvingCurve (row10Design a T ha hb hT hT1) 3.60144389 7.378336) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| := by
  exact classDRow10_measure a T ha hb hT hT1 P.positiveDecay

#print axioms row6_measure_of_curve
#print axioms row10_measure_of_curve
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
