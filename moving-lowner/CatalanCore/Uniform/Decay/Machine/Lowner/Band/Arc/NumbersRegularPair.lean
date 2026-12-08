module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.RegularSpherePair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.NumbersRegularInputs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux Band
open CatalanCore.Uniform.Decay.Class
 theorem exists_numbers_regular_pair {D : ClassDRationalDesign} (n : Numbers D) (hb : n.oldBand=false) :
    Nonempty (RegularHeightClockPair n.data n.toNumbersAlgebra.potential n.J) := by
  obtain ⟨hp,h1,he,hr,hJ0,hJd⟩ := numbers_regular_inputs n hb
  apply exists_regular_cover_pair n.data n.admissible n.endpoints_uncharged n.toNumbersAlgebra.phase_spec.1
    n.toNumbersAlgebra.phase_spec.2.2.1 n.toNumbersAlgebra.phase_spec.2.1 n.toNumbersAlgebra.phase_spec.2.2.2
    n.N_degree n.discriminant_degree n.even_roots n.phase_infinity_mark n.H_roots_real hp h1 he hr hJ0 hJd
  · intro x hx
    apply n.real_signs.1 x
    rw [(n.old_point hb).1]
    exact hx
  · intro x hx
    apply n.real_signs.2.2 x
    rw [(n.old_point hb).2]
    exact hx
  · exact n.raw_height
#print axioms exists_numbers_regular_pair
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

