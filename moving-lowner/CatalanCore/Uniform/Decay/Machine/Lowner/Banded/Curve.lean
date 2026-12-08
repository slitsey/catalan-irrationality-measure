module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Physical
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class

/-- The common final link for bands, opened probes, reflected endpoints,
coincident heads and arbitrary pole multiplicities. -/
 theorem solving_curve {D : ClassDRationalDesign} {L J : ℝ} {U V phase phasePrimitive : ℝ → ℝ}
    (P : PhysicalData D L J U V phase phasePrimitive) (rho rate delta : ℝ)
    (hJ : J<0) (hdelta : 0<delta)
    (hprobe : ∀ i : Fin D.blocks.common.n, ∀ x ∈ Icc
      ((D.blocks.common.block i).u:ℝ) ((D.blocks.common.block i).v:ℝ), 2*U x ≤ rho)
    (hrate : rate ≤ P.endpointValue-(D.blocks.totalMass:ℝ)*delta) :
    ∃ (x : ℝ) (C : Curve (ep D)), C.pt=resolve D x ∧ AllowedContour D C.pt (C.Γ 0) ∧
      C.Solves rho 1 (countError D) ∧ rate ≤ C.D ∧
      C.D=P.endpointValue-(D.blocks.totalMass:ℝ)*delta := by
  have hp : ∀ i : Fin D.blocks.common.n, ∀ x ∈ Icc
      ((D.blocks.common.block i).u:ℝ) ((D.blocks.common.block i).v:ℝ),
      -rho ≤ idealGap D P.charge L x := by
    intro i x hx
    rw [P.real_trace]
    linarith [hprobe i x hx]
  have hd : helperDeficit D (fun x : ℝ => idealGap D P.charge L x) J ≤ endpointDeficit D V J :=
    (helper_deficit_eq D _ U V J P.boundary P.real_trace P.U_continuous P.V_derivative).le
  obtain ⟨x,C,_,_,_,_,hpt,hΓ,hS,hD⟩ := exists_solving_charge_of_support
    D P.charge P.ball P.mass L J (endpointDeficit D V J) rho hJ P.symmetric
    P.boundary P.freeArc P.support P.zero hp hd delta hdelta
  have he : C.D=P.endpointValue-(D.blocks.totalMass:ℝ)*delta := by rw [hD,P.ideal_rate]
  exact ⟨x,C,hpt,hΓ,hS,he.symm ▸ hrate,he⟩
#print axioms solving_curve
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded

