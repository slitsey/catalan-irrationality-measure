module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSignsMarked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseChain
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Fields

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open CoverAux Band
open CatalanCore.Uniform.Decay.Class

/-- Assemble N1--N4 from the two finite algebraic sign certificates and the
checked value leaves. All free reals use the canonical C44 definitions. -/
noncomputable def numbers_of_certificates {D : ClassDRationalDesign} (a : NumbersAlgebra D)
    (trace : NumbersAlgebra.TraceSigns.Certificate a) (phase : NumbersAlgebra.PhaseChain.Certificate a)
    (rho loss : ℚ) (values : ValueLayout.FreeFacts a rho loss) : Numbers D := by
  have ht := NumbersAlgebra.TraceSigns.finiteChecks_of_certificate a trace values.phase_mark values.level_pos values.old_zero
  have hp := NumbersAlgebra.phase_fields a values.phase_mark phase
  exact {
    toNumbersAlgebra := a
    L := a.levelValue
    rho := ValueLayout.freeRho a rho
    delta := loss
    zeta := ValueLayout.freeZeta a
    kappa := ValueLayout.freeKappa a rho
    phase_mark := values.phase_mark
    level_eq := rfl
    level_pos := values.level_pos
    old_zero := values.old_zero
    raw_height := values.raw_height
    marking := hp.marking
    trace_points := ht.trace_points
    trace_bands := ht.trace_bands
    density_endpoints := hp.density_endpoints
    density_band_ends := hp.density_band_ends
    density_critical := hp.density_critical
    density_gaps := hp.density_gaps
    width := values.width
    probe_level := values.probe_level
    complementarity := values.complementarity
    loss_pos := values.loss_pos
    probe_zero := ht.probe_zero
    probe_one := ht.probe_one
    probe_critical := ht.probe_critical
    probe_bands := ht.probe_bands }

 theorem numbers_of_certificates_algebra {D : ClassDRationalDesign} (a : NumbersAlgebra D)
    (trace : NumbersAlgebra.TraceSigns.Certificate a) (phase : NumbersAlgebra.PhaseChain.Certificate a)
    (rho loss : ℚ) (values : ValueLayout.FreeFacts a rho loss) :
    (numbers_of_certificates a trace phase rho loss values).toNumbersAlgebra=a := rfl

 theorem numbers_of_certificates_rho {D : ClassDRationalDesign} (a : NumbersAlgebra D)
    (trace : NumbersAlgebra.TraceSigns.Certificate a) (phase : NumbersAlgebra.PhaseChain.Certificate a)
    (rho loss : ℚ) (values : ValueLayout.FreeFacts a rho loss) :
    (numbers_of_certificates a trace phase rho loss values).rho≤(rho : ℝ) := values.rho_le

#print axioms numbers_of_certificates
#print axioms numbers_of_certificates_rho
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

