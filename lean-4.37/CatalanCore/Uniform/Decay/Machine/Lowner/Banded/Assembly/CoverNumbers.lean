module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.CoverPrimitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Physical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Infinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open LownerSheet CoverAux

 theorem numbers_continued_raw {D : ClassDRationalDesign} (n : Numbers D) (x : ℝ) :
    (Band.continuedPotential n.toNumbersAlgebra.potential (rawRealSheet n.data.ξ n.data.η x)).re=
      n.toNumbersAlgebra.U x := by
  rw [rawRealSheet_eq_coordinate]
  rfl

 theorem numbers_cover_limits {D : ClassDRationalDesign} (n : Numbers D)
    (leg : AnalyticLeg) (ha : leg.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I)
    (hJ : leg.γ 1=(n.J:ℂ)) (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im) :
    Tendsto (reflectedField (physicalTheta leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase))) (cocompact ℂ) (𝓝 0) ∧
    Tendsto (fun z => z*reflectedField (physicalTheta leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase)) z) (cocompact ℂ) (𝓝 0) ∧
    ∀ x : ℝ,Tendsto (fun y => reflectedPotential leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.potential) (LownerField.vertical x y)-2*Real.pi*y)
      atTop (𝓝 (-2*n.L)) := by
  have hp := n.toNumbersAlgebra.phase_spec
  exact cover_infinity_limits n.data n.admissible n.N_degree n.discriminant_degree n.even_roots
    hp.1 hp.2.2.1 hp.2.1 n.toNumbersAlgebra.potential_differentiable
    (n.data.potential_I _) n.toNumbersAlgebra.potential_derivative n.phase_infinity_mark
    leg n.J ha hJ hup n.level_eq

 theorem numbers_cover_primitive {D : ClassDRationalDesign} (n : Numbers D)
    {ι : Type} [Fintype ι] (S : LegSystem ι) (leg : AnalyticLeg)
    (ha : leg.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I) (hJ : leg.γ 1=(n.J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (clock : ClockedLift leg n.data.ξ n.data.η n.toNumbersAlgebra.potential)
    (hcarrier : leg.range ⊆ S.supp) :
    PrimitiveData S (reflectedField (physicalTheta leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase)))
      (reflectedPotential leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.potential)) n.L := by
  have hp := n.toNumbersAlgebra.phase_spec
  apply cover_primitive_data S n.data n.admissible n.endpoints_uncharged n.N_degree
    n.discriminant_degree n.even_roots hp.1 hp.2.2.1 hp.2.1
    n.toNumbersAlgebra.potential_differentiable (n.data.potential_I _)
    n.toNumbersAlgebra.potential_derivative
    (n.data.potential_odd hp.1 hp.2.2.2) n.phase_infinity_mark leg n.J ha hJ hup clock hcarrier
    _ n.level_eq
  rw [numbers_continued_raw]
  exact n.U_J_zero

 theorem numbers_cover_real_trace {D : ClassDRationalDesign} (n : Numbers D)
    (leg : AnalyticLeg) (ha : leg.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I)
    (hJ : leg.γ 1=(n.J:ℂ)) (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im) :
    ∀ x : ℝ,reflectedPotential leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.potential) (x:ℂ) = -2*n.physicalU x := by
  have hp := n.toNumbersAlgebra.phase_spec
  have hW := n.toNumbersAlgebra.potential_differentiable
  have hodd := continuedPotential_odd hW (n.data.potential_odd hp.1 hp.2.2.2)
  have hclosed := Band.continuedPotential_continuous n.data n.admissible n.endpoints_uncharged
    hp.1 hW hp.2.1 n.toNumbersAlgebra.potential_derivative
  have hboundary : ∀ x : ℝ,x≠0 → ContinuousWithinAt
      (Band.continuedPotential n.toNumbersAlgebra.potential) upper (x:ℂ) :=
    fun x hx => continuedPotential_boundary hclosed hx
  have hzero : (Band.continuedPotential n.toNumbersAlgebra.potential
      (rawRealSheet n.data.ξ n.data.η n.J)).re=0 := by
    rw [numbers_continued_raw]
    exact n.U_J_zero
  intro x
  have hh := physical_real_trace leg n.data.ξ n.J n.admissible.η_pos ha hJ hup
    (Band.continuedPotential n.toNumbersAlgebra.potential) hodd hboundary hzero x
  simpa only [numbers_continued_raw,Numbers.physicalU] using hh
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.numbers_cover_limits
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.numbers_cover_primitive
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.numbers_cover_real_trace
