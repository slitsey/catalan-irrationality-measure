module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Defs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

open Polynomial
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2

noncomputable def charges : List (ℝ × ℝ) :=
  [(-(Numbers.g : ℝ), -1), (0, -2), (1, 1 / 2), ((Numbers.e : ℝ), 1 / 2)]

theorem charges_weight : (charges.map Prod.snd).sum = -2 := by norm_num [charges]

theorem charges_firstMoment : firstMoment charges = (Numbers.g : ℝ) + (1 + Numbers.e) / 2 := by
  simp [charges, firstMoment]
  ring

/-- The positive finite arc end is the negative-coordinate deck lift of J. -/
theorem junction_height_positive {j : ℝ}
    (hj : (Numbers.jLo : ℝ) ≤ j) : 0 < j + firstMoment charges / 2 := by
  rw [charges_firstMoment]
  have h : 0 < (Numbers.jLo : ℝ) + ((Numbers.g : ℝ) + (1 + Numbers.e) / 2) / 2 := by
    norm_num [Numbers.jLo, Numbers.g, Numbers.e, Numbers.c]
  linarith

/-- The double closed probe is retained as two coincident real radical factors. -/
noncomputable def coverData (v : Numbers.Values) : CoverAux.Data where
  ξ := v.xi
  η := v.eta
  A := v.A
  e := Numbers.e
  heads := [(0, 1), (-(Numbers.g : ℝ), 1)]
  roots := [v.s, v.s]
  N := Numbers.numerator v.v
  H := 1

theorem coverData_P (v : Numbers.Values) :
    (coverData v).P = X ^ 2 * (X + C (Numbers.g : ℝ)) := by
  simp [coverData, CoverAux.Data.P, CoverAux.poles]
  ring

theorem coverData_E (v : Numbers.Values) : (coverData v).E = Numbers.energy := by
  rw [CoverAux.Data.E, coverData_P]
  simp only [coverData, Numbers.energy, map_one]
  ring

theorem coverData_characteristic (v : Numbers.Values) (hv : Numbers.AlgebraicN1 v) :
    (coverData v).N ^ 2 - (coverData v).E =
      C (coverData v).A * (coverData v).H ^ 2 * (coverData v).Q *
        CoverAux.branches (coverData v).roots := by
  rw [coverData_E]
  change Numbers.numerator v.v ^ 2 - Numbers.energy = _
  rw [hv.factor]
  simp [coverData, CoverAux.Data.Q, CoverAux.branches]
  ring

#print axioms junction_height_positive
#print axioms coverData_characteristic

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2


