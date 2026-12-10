module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Point
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.BandJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.NumbersPair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.NumbersRegularPair
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class
open LownerSheet CoverAux Assembly

/-- The same proved physical pair interface for a band or a regular point. -/
structure PairData {D : ClassDRationalDesign} (n : Numbers D) where
  leg : AnalyticLeg
  endpoint : ℂ
  clock : ClockedLift leg n.data.ξ n.data.η n.toNumbersAlgebra.potential
  arc : BandArc.HeightArc n.data.ξ n.data.η n.toNumbersAlgebra.potential endpoint
  tip : leg.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I
  junction : leg.γ 1=(n.J:ℂ)
  upper : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im
  raw_start : arc.lift arc.a=(Band.rawLift n.data n.J:ℂ)
  mass_clock : clock.clock 1=arc.b-arc.a
  synchronization : ∀ t ∈ Icc (0:ℝ) 1,arc.gamma (arc.b-clock.clock t)=leg.γ (t:ℂ)
  chord : ∃ K : ℝ,0≤K ∧ ∀ s ∈ Icc arc.a arc.b,∀ t ∈ Icc arc.a arc.b,
    |s-t|≤K*‖arc.gamma s-arc.gamma t‖
  freeArc : FreeArcHypotheses (reflectedPotential leg n.data.ξ n.data.η n.J
    (Band.continuedPotential n.toNumbersAlgebra.potential)) n.J leg.range
  jump : ∀ t ∈ Ioo (0:ℝ) 1,GJump leg (fun τ => clock.p τ/(Real.pi:ℂ))
    (fun z => physicalTheta leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase) z-(Real.pi:ℂ)*I) t

noncomputable def pair_of_band {D : ClassDRationalDesign} (n : Numbers D) {endpoint : ℂ}
    (P : BandArc.HeightClockPair n.data n.toNumbersAlgebra.potential endpoint)
    (hJ : P.geometry.leg.γ 1=(n.J:ℂ))
    (hraw : P.arc.lift P.arc.a=(Band.rawLift n.data n.J:ℂ)) : PairData n where
  leg := P.geometry.leg
  endpoint := endpoint
  clock := P.geometry.clocked
  arc := P.arc
  tip := P.geometry.tip
  junction := hJ
  upper := P.geometry.upper
  raw_start := hraw
  mass_clock := P.mass_clock.symm
  synchronization := P.parameter_eq
  chord := P.chord
  freeArc := bandPair_freeArc n.data n.admissible P hJ n.toNumbersAlgebra.potential_differentiable
    (n.data.potential_odd n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.2.2)
  jump := numbers_band_jump n P hJ

noncomputable def pair_of_regular {D : ClassDRationalDesign} (n : Numbers D)
    (P : BandArc.RegularHeightClockPair n.data n.toNumbersAlgebra.potential n.J) : PairData n where
  leg := P.geometry.leg
  endpoint := P.endpoint
  clock := P.geometry.clocked
  arc := P.arc
  tip := P.geometry.tip
  junction := P.junction
  upper := P.geometry.upper
  raw_start := P.raw_start
  mass_clock := P.mass_clock.symm
  synchronization := P.parameter_eq
  chord := P.chord
  freeArc := regular_pair_freeArc n P
  jump := numbers_regular_jump n P

theorem exists_pair {D : ClassDRationalDesign} (n : Numbers D) : Nonempty (PairData n) := by
  cases hb : n.oldBand
  · obtain ⟨P⟩ := BandArc.exists_numbers_regular_pair n hb
    exact ⟨pair_of_regular n P⟩
  · obtain ⟨j,P,hproj,hJ,hbank,hraw⟩ := BandArc.exists_numbers_band_pair n hb
    exact ⟨pair_of_band n P hJ hraw⟩

noncomputable def selectPair {D : ClassDRationalDesign} (n : Numbers D) : PairData n :=
  Classical.choice (exists_pair n)
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.exists_pair
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.selectPair
