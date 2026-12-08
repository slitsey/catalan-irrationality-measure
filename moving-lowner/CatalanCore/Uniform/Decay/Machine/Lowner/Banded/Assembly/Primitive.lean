module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Potential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialDerivative
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open LownerSheet CoverAux

/-- Construct the primitive input from the actual physical sheet and a Cover
primitive germ. Continuity, reflection, the physical differential and vertical
normalization are proved here. Endpoint boundary values remain explicit. -/
noncomputable def primitive_of_germ {ι : Type} [Fintype ι] (S : LegSystem ι)
    (leg : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    (ha : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : leg.γ 1=(J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (hcarrier : leg.range ⊆ S.supp)
    (Θ W : ℂ → ℂ) (hW : DifferentiableOn ℂ W upper) (hWI : W I=0)
    (hodd : ∀ w ∈ upper,W (deck w) = -W w) (clock : ClockedLift leg ξ η W)
    (hboundary : ∀ x : ℝ,x≠0 → ContinuousWithinAt W upper (x:ℂ))
    (hJpos : (W (rawRealSheet ξ η J)).re=0)
    (hJneg : (W (deck (rawRealSheet ξ η J))).re=0)
    (hder : ∀ w ∈ upper,HasDerivAt W (Θ w*deriv (projection ξ η) w) w)
    (r : ℂ → ℂ) (hr : AnalyticAt ℂ r 0) {C : ℂ} (hr0 : r 0=C)
    (he : ∀ᶠ ζ : ℂ in 𝓝 0,ζ ∈ upper → r ζ=W (deck ζ)-(Real.pi:ℂ)*I*projection ξ η (deck ζ)) :
    PrimitiveData S (reflectedField (physicalTheta leg ξ η J Θ))
      (reflectedPotential leg ξ η J W) C.re := by
  refine ⟨reflectedPotential_continuous leg ξ η J W
    (upperPotential_continuousOn_closedUpper leg hη ha hJ hup hW hWI hodd clock hboundary hJpos hJneg),
    reflectedPotential_reflection leg ξ η J W,?_,?_⟩
  · intro z hi hz
    have hzL : z ∉ leg.range := fun hh => hz (hcarrier hh)
    have hg : reflectedField (physicalTheta leg ξ η J Θ) z+(Real.pi:ℂ)*I=
        physicalTheta leg ξ η J Θ z := by
      rw [reflectedField_upper _ hi.le,sub_add_cancel]
    rw [hg]
    exact reflectedPotential_hasFDerivAt leg hη ha hJ hder hi hzL
  · exact potential_limit_of_germ leg ξ J hη ha hJ W r hr hr0 he
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.primitive_of_germ

