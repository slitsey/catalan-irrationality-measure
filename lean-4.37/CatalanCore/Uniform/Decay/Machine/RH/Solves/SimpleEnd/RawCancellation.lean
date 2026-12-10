module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ScalarCancellation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LensCancellation

@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set CatalanMeasure.Parametric

def openingCharacter {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ) : ℂ :=
  ![1,1,gapPhase C j,gapPhase C j,(gapPhase C j)⁻¹^2,1] k

theorem rawRowWeight_factor (p : Beta.Tuple) (t z : ℂ) (right : Bool) :
    rawRowWeight p t right z =
      (-(Real.pi*Complex.I)*(if right then t/2 else 1)/Beta.sq z)*Seams.rowProduct p z := by
  unfold rawRowWeight Seams.rowProduct
  ring

theorem EndDisc.raw_cancellation {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (B : EndDisc E) (hk : k ≠ 1)
    (j : ℕ) (t : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z)*
      physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k =
      openingCharacter C k j*rawOpeningWeight P k j t o z := by
  have he := B.nominal_cancellation hP j hz him
  have hp := B.phases z hz
  have hrow := Seams.rowProduct_tuple P j o hp.singular_ne.2.1
    (Weights.one_sub_inv_ne_zero hp.singular_ne.2.1 hp.singular_ne.2.2)
  have hcol := Seams.columnProduct_tuple P j o hp.singular_ne.2.1
    (sub_ne_zero.mpr (Ne.symm hp.singular_ne.2.2))
  have hs := Weights.sign_ne_zero P (0 : Offset P) ⟨j%2,Nat.mod_lt j (by norm_num)⟩
  rw [he]
  fin_cases k <;> norm_num at hk
  all_goals simp [nominalCharacter,nominalScalar,openingCharacter,rawOpeningWeight,
    physicalBandWeight,rawRowWeight_factor,hrow,hcol,leftWeight,rightWeight,hs]
  all_goals try simp only [show sign P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ = sign P 0 ⟨j%2,Nat.mod_lt j (by norm_num)⟩ from rfl]
  all_goals field_simp [hs]
  all_goals ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
