module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.RepresentativeData
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetConstant

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def rateParameterRadius (j : ℕ) : ℂ :=
  if j=0 then constantValue unitBases ⟨0,0,0,1⟩ (nodeListDelta,0) else
    constantValue unitBases ⟨0,0,0,2⟩ (affineFamilySlopeIntegers[j-1]!*nodeListDelta,0)

noncomputable def rateParameterFunction (j : Fin 4) (η : Fin 4 → ℝ) (_ : ℂ) : ℂ :=
  (constantValue unitBases ⟨0,0,0,1⟩ (unitCentre[j.val]!,0)+(η 0:ℂ)*rateParameterRadius j.val)+
    (if j.val=0 then 0 else
      constantValue unitBases ⟨0,0,0,0⟩ (0,0)+
        (η j:ℂ)*constantValue unitBases ⟨13,13,0,0⟩ (1,0))

 theorem rateParameterJet_meaning (j : Fin 4) :
    Nonempty ((Arithmetic.Representative.parameterJet j.val).Realizes 4 unitBases 2048 unitScale
      (rateParameterFunction j)) := by
  have hs : 0<unitScale := by decide
  have hpos (den : Powers) : 0<den.value unitBases :=
    Powers.value_pos unitBases den (by decide) (by decide) (by decide) hs
  let rad := if j.val=0 then Poly.constant (nodeListDelta,0) ⟨0,0,0,1⟩ else
    Poly.constant (affineFamilySlopeIntegers[j.val-1]!*nodeListDelta,0) ⟨0,0,0,2⟩
  have hr : Realizes unitBases 2048 rad (fun _ => rateParameterRadius j.val) := by
    dsimp [rad,rateParameterRadius]
    split_ifs
    all_goals exact realizes_constant unitBases 2048 _ _
  have hrad : 0<rad.denominator.value unitBases := by
    dsimp [rad]
    split_ifs <;> exact hpos _
  have hm := Jet.Realizes.variable
    (realizes_constant unitBases 2048 (unitCentre[j.val]!,0) ⟨0,0,0,1⟩) hr
    (hpos _) hrad hs (0:Fin 4)
  have he : (if j.val=0 then Jet.constant 4 unitBases unitScale (Poly.constant (0,0)) else
      Jet.variable 4 unitBases unitScale (Poly.constant (0,0))
        (Poly.constant (1,0) ⟨13,13,0,0⟩) j.val).Realizes 4 unitBases 2048 unitScale
      (fun η _ => if j.val=0 then 0 else constantValue unitBases ⟨0,0,0,0⟩ (0,0)+
        (η j:ℂ)*constantValue unitBases ⟨13,13,0,0⟩ (1,0)) := by
    by_cases hj : j.val=0
    · simp only [hj,↓reduceIte]
      simpa [constantValue,GaussianInt.toComplex_def'] using
        Jet.Realizes.constant 4 (realizes_constant unitBases 2048 (0,0) ⟨0,0,0,0⟩) (hpos _) hs
    · simp only [hj,↓reduceIte]
      exact Jet.Realizes.variable (realizes_constant unitBases 2048 (0,0) ⟨0,0,0,0⟩)
        (realizes_constant unitBases 2048 (1,0) ⟨13,13,0,0⟩) (hpos _) (hpos _) hs j
  exact ⟨hm.add (by decide) (by decide) (by decide) hs he⟩

#print axioms rateParameterJet_meaning
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

