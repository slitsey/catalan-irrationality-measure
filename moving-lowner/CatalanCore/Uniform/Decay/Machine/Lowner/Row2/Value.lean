module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.JunctionProof
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
open Set Numbers

noncomputable def D0 (v : Values) : ℝ := Energy.row2Value (Energy.row2V v) (g:ℝ) (e:ℝ)
noncomputable def deficit (v : Values) (j : ℝ) : ℝ :=
  2*(Energy.row2V v (-(g:ℝ))+Energy.row2V v 0-2*Energy.row2V v j)

theorem D0_lower (v : Values) (hb : Box v) : (401351:ℝ)/100000 ≤ D0 v := D_lower v hb

theorem twice_U_upper (v : Values) (hb : Box v) :
    2*Energy.row2U v v.s ≤ (80129:ℝ)/10000 := U_upper v hb

theorem junction_height {j : ℝ} (hj : -(27:ℝ)/100 < j) :
    0 < j + (Energy.row2Charges.map fun q => q.2*q.1).sum/2 := by
  norm_num [Energy.row2Charges,g,e,c]
  linarith

def loss : ℚ := 1/1000000

theorem loss_pos : (0:ℝ) < (loss:ℝ) := by norm_num [loss]

theorem rate_after_loss (v : Values) (hb : Box v) :
    (40135:ℝ)/10000 ≤ D0 v - (281/255:ℝ)*(loss:ℝ) := by
  have h := D0_lower v hb
  norm_num [loss] at *
  linarith

/-- Actual row2 data with all numeric values required by the pilot root,
including the positive finite cover height, without external certificates. -/
theorem exists_values :
    ∃ (v : Values) (j : ℝ), N1 v j ∧ Box v ∧ j ∈ Ioo (-(27:ℝ)/100) (-(26:ℝ)/100) ∧
      Energy.row2U v j = 0 ∧ N2 v.v ∧
      (401351:ℝ)/100000 ≤ D0 v ∧ 2*Energy.row2U v v.s ≤ (80129:ℝ)/10000 ∧
      0 < j+(Energy.row2Charges.map fun q => q.2*q.1).sum/2 := by
  obtain ⟨v,j,hn,hb,hj,hu,_,_,hN2⟩ := Energy.exists_row2_numbers
  exact ⟨v,j,hn,hb,hj,hu,hN2,D0_lower v hb,twice_U_upper v hb,junction_height hj.1⟩

#print axioms D0_lower
#print axioms twice_U_upper
#print axioms exists_values
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
