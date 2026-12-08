module

public import CatalanCore.Uniform.Content.Generic.UR.RowIRLocal
public import CatalanCore.Uniform.Content.Generic.UR.Readoff
public import CatalanCore.Uniform.Content.Generic.UR.RowIRComputable
public import CatalanCore.Uniform.Content.Generic.UR.RowIRRationalVal

@[expose] public section

/-! The exact C27 factorial-summand read-off, at the full integer positions. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

/-- The coefficients before the Gamma form's factorial normalizer. -/
def rowIrRawCoeff {K : Type*} [Field K] (D : GammaData) (n : ℕ) (par : String → ℚ)
    (k : Option ℕ) : K :=
  let C := Conf.ofFamily (D.split n par).family n
  ∑ a ∈ C.pts, ∑ i ∈ range (C.poleOrd a), irTerm C D.order a i k

/-- The coefficients of the finite expression in IR1, using the Gamma
dictionary's exact configuration. -/
def rowIrCoeff {K : Type*} [Field K] (D : GammaData) (n : ℕ) (par : String → ℚ)
    (k : Option ℕ) : K :=
  (D.nFormVal n par : K) * rowIrRawCoeff D n par k

/-- The lowest pole rung of the normalized factorial summand.
The empty polar part has coefficient content top. -/
def rowIrRead (D : GammaData) (n p : ℕ) (par : String → ℚ) : WithTop ℤ :=
  let C := Conf.ofFamily (D.split n par).family n
  (irReadVal p (D.nFormVal n par) : WithTop ℤ) +
    (C.pts.filter fun a => 0 < C.poleOrd a).inf fun a =>
      (irPoleRung C p D.order a : WithTop ℤ)

/-- C27's exact term certificate for the IR1 coefficient vector. The bulk
range is checked on the same integer configuration that supplies the rungs. -/
theorem rowIrRead_sound {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
    (D : GammaData) (n p : ℕ) (par : String → ℚ) (hp : p.Prime) (hpv : PAdicVal v p)
    (hbulk : ConfRange (Conf.ofFamily (D.split n par).family n) p)
    (k : Option ℕ) :
    rowIrRead D n p par ≤ v (rowIrCoeff D n par k) := by
  let C := Conf.ofFamily (D.split n par).family n
  unfold rowIrRead rowIrCoeff rowIrRawCoeff
  dsimp only
  rw [ir_read_val_eq, AddValuation.map_mul, v_ratCast hpv _ (D.nFormVal_ne_zero n par)]
  refine add_le_add le_rfl ?_
  apply AddValuation.map_le_sum
  intro a ha
  by_cases hm : 0 < C.poleOrd a
  · exact le_trans (Finset.inf_le (f := fun b => (irPoleRung C p D.order b : WithTop ℤ))
       (mem_filter.mpr ⟨ha, hm⟩))
      (ir_pole_valuation (bulk_of_range hp hpv hbulk a) ha hpv k)
  · have hz : C.poleOrd a = 0 := Nat.eq_zero_of_not_pos hm
    change _ ≤ v (∑ i ∈ range (C.poleOrd a), irTerm C D.order a i k)
    simp [hz, v.map_zero]

end

end CatalanCore.Uniform.Content.Generic.UR
