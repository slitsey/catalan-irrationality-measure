module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Export
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Regularity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux

/-- The band endpoint/exhaustion analysis supplies E; Cover supplies every
analytic and noncritical hypothesis needed for the actual positive arc. -/
 theorem exists_levelArc (d : Data) (h : d.Admissible) (hH : Band.HRootsReal d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w) (hzero : Θ I=0)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : Arc.Ends (d.potential Θ) X) (e : Fin 3) :
    Nonempty (Arc.LevelArc I E e) := by
  exact Arc.exists_levelArc E (by norm_num)
    (fun w hw => d.potential_analyticAt hΘ hw)
    (d.potential_order_I h hΘ hzero hexp)
    (Band.positive_locus_regular_of_HRootsReal d h hH (d.potential_I Θ) hexp
      (fun w hw => (d.potential_hasDerivAt hΘ hw).deriv)) e

#print axioms exists_levelArc
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

