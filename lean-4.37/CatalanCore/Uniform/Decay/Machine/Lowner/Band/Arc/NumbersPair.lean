module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.SpherePair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Bank
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Infinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux Band
open CatalanCore.Uniform.Decay.Class
 theorem exists_numbers_band_pair {D : ClassDRationalDesign} (n : Numbers D) (hb : n.oldBand=true) :
    ∃ j : ℝ, ∃ P : HeightClockPair n.data n.toNumbersAlgebra.potential (j:ℂ),
      n.data.realProjection j=n.J ∧ P.geometry.leg.γ 1=(n.J:ℂ) ∧
      j=-(rawLift n.data n.J)⁻¹ ∧ P.arc.lift P.arc.a=(rawLift n.data n.J:ℂ) := by
  obtain ⟨hi,hband,hleft,hright,hq,hJ,hmark⟩ :=
    n.old_band_inputs hb
  obtain ⟨hHL,hHR⟩ := n.band_H_endpoints hi
  obtain ⟨hcL,hcR⟩ := n.simple_endpoints n.old hi
  obtain ⟨j,P,hproj,hJ⟩ := exists_pair_of_band_certificate n.data n.admissible n.toNumbersAlgebra.certificate n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.2.1 n.toNumbersAlgebra.phase_spec.2.1
    n.toNumbersAlgebra.phase_spec.2.2.2 n.N_degree n.discriminant_degree n.even_roots n.phase_infinity_mark
    n.H_roots_real hi hHL hHR hcL hcR hband hleft hright hq hJ hmark
  have hbank := HeightArc.start_eq_raw_of_negative_height n.data n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 n.toNumbersAlgebra.phase_spec.2.2.2 P.arc
    (by rw [P.start,P.finish]; exact P.positive) hproj n.raw_height
  exact ⟨j,P,hproj,hJ,hbank.1,hbank.2⟩
#print axioms exists_numbers_band_pair
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc


