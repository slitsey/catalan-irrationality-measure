module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Curve
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.UR

 theorem Pilot.positiveDecay {D : ClassDRationalDesign} {t : ValueTargets} (P : Pilot D t) :
    HasScaledDecayD (classDPositiveFamily D.toClassDDesign) D.toClassDDesign.nativeScale 2 t.rate t.rho :=
  Row2.Root.scaledDecay_positive D.toClassDDesign P.scaledDecay

namespace Rows
 theorem row11_measure (a : ℕ) (ha : 1≤a) (hb : a≤6)
    (hphysical : PhysicalBuilder row11 row11Bracket row11Ranges row11ValueData row11Targets (row11Design a ha hb)) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℤ,
      (q:ℝ)^(-(43.937:ℝ)) < |(hurwitzTail2 ((a:ℚ)/7)-CatalanCore.Uniform.Zeta2FirstTale.zeta2)-(n:ℝ)/q| := by
  obtain ⟨P⟩ := row11_pilot a ha hb hphysical
  apply classDRow11_measure a ha hb
  convert P.positiveDecay using 1 <;> norm_num [row11Targets]

 theorem row15Quarter_measure
    (hphysical : PhysicalBuilder row15 row15Bracket row15Ranges row15ValueData row15Targets
      (row15Design (1/4) (Or.inl rfl))) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℤ, (q:ℝ)^(-(18.856:ℝ)) <
      |(CatalanLambda.Decay.catalanG+5*Real.pi^2/48)-(n:ℝ)/q| := by
  obtain ⟨P⟩ := row15_pilot (1/4) (Or.inl rfl) hphysical
  apply classDRow15Quarter_measure
  convert P.positiveDecay using 1 <;> norm_num [row15Targets]

 theorem row15ThreeQuarters_measure
    (hphysical : PhysicalBuilder row15 row15Bracket row15Ranges row15ValueData row15Targets
      (row15Design (3/4) (Or.inr rfl))) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℤ, (q:ℝ)^(-(18.856:ℝ)) <
      |(CatalanLambda.Decay.catalanG-5*Real.pi^2/48)-(n:ℝ)/q| := by
  obtain ⟨P⟩ := row15_pilot (3/4) (Or.inr rfl) hphysical
  apply classDRow15ThreeQuarters_measure
  convert P.positiveDecay using 1 <;> norm_num [row15Targets]
end Rows
#print axioms Rows.row11_measure
#print axioms Rows.row15Quarter_measure
#print axioms Rows.row15ThreeQuarters_measure
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
