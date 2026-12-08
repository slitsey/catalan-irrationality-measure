module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Values
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Types
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open Set Filter Topology
open CatalanCore.Uniform.Decay.Class

/-- The row's finite probe and decay-rate check, expressed in certified
endpoint descriptor values. -/
def RateCheck {D : ClassDRationalDesign} (n : Numbers D) (rate rho : ℝ) : Prop :=
  n.rho≤rho ∧ rate≤n.certifiedEndpointValue-(D.blocks.totalMass:ℝ)*n.delta

noncomputable def solvingCurve_of_charge {D : ClassDRationalDesign} (n : Numbers D)
    (c : n.ChargeData) (rate rho : ℝ) (h : RateCheck n rate rho) :
    Rows.SolvingCurve D rate rho := by
  let P := n.physicalData c
  have hrate : rate≤P.endpointValue-(D.blocks.totalMass:ℝ)*n.delta := by
    simpa only [P,n.endpointValue_certified c] using h.2
  have hp : ∀ i : Fin D.blocks.common.n,∀ x ∈ Icc ((D.blocks.common.block i).u:ℝ)
      ((D.blocks.common.block i).v:ℝ),2*n.physicalU x≤rho := by
    intro i x hx
    exact (n.physical_probe_bound x (n.common_intervals i hx)).trans h.1
  have ex := Banded.solving_curve P rho rate n.delta n.toNumbersAlgebra.J_negative n.loss_pos hp hrate
  let x := Classical.choose ex
  let C := Classical.choose (Classical.choose_spec ex)
  have hc := Classical.choose_spec (Classical.choose_spec ex)
  exact ⟨C,x,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.solvingCurve_of_charge
