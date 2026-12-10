module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.AssemblyInputs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityRaw
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.SphereEnds

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

 theorem phase_infinity_mark : phaseInfinityValue n.data=(Real.pi : ℂ)*I := n.phase_mark

 theorem rawTrace_infinity_limits :
    Tendsto n.toNumbersAlgebra.U atBot (𝓝 (-n.L)) ∧ Tendsto n.toNumbersAlgebra.U atTop (𝓝 n.L) := by
  have hh := rawTrace_limits_of_N1 n.data n.admissible n.endpoints_uncharged
    n.N_degree n.discriminant_degree n.even_roots n.toNumbersAlgebra.phase_spec.1
    n.toNumbersAlgebra.phase_spec.2.2.1 n.toNumbersAlgebra.phase_spec.2.1
    n.toNumbersAlgebra.potential_differentiable (n.data.potential_I n.toNumbersAlgebra.phase)
    n.toNumbersAlgebra.potential_derivative
    (n.data.potential_odd n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.2.2)
    n.phase_infinity_mark
  have hL : (levelInfinityValue n.data).re= -n.L := by
    change (levelInfinityValue n.data).re= -n.L
    rw [n.level_eq]
    simp only [NumbersAlgebra.levelValue,levelInfinityValue,neg_neg]
  change Tendsto (fun x : ℝ => rawTrace n.data n.toNumbersAlgebra.potential x) atBot (𝓝 (-n.L)) ∧
    Tendsto (fun x : ℝ => rawTrace n.data n.toNumbersAlgebra.potential x) atTop (𝓝 n.L)
  simpa only [hL,neg_neg] using hh

 theorem real_signs :
    (∀ x < n.old.1, n.toNumbersAlgebra.U x<0) ∧
    (∀ x ∈ Icc n.old.1 n.old.2, n.toNumbersAlgebra.U x=0) ∧
    (∀ x, n.old.2<x → 0<n.toNumbersAlgebra.U x) :=
  n.real_signs_of_limits n.rawTrace_infinity_limits.1 n.rawTrace_infinity_limits.2

 theorem old_band_inputs (hb : n.oldBand=true) :
    n.old ∈ n.toNumbersAlgebra.certificate.bands ∧
    (∀ x ∈ Icc n.old.1 n.old.2, rawTrace n.data n.toNumbersAlgebra.potential x=0) ∧
    (∀ x < n.old.1, rawTrace n.data n.toNumbersAlgebra.potential x<0) ∧
    (∀ x > n.old.2, 0<rawTrace n.data n.toNumbersAlgebra.potential x) ∧
    (n.old.1+n.old.2)/2 ∈ Ioo n.old.1 n.old.2 ∧
    (n.J-n.old.1)*(n.J-n.old.2)=0 ∧
    (rawPhase n.data n.toNumbersAlgebra.phase ((n.old.1+n.old.2)/2)).im *
      (2*n.J-n.old.1-n.old.2)>0 :=
  n.old_band_inputs_of_limits hb n.rawTrace_infinity_limits.1 n.rawTrace_infinity_limits.2
 theorem sphere_ends (hb : n.oldBand=true) :
    ∃ j : ℝ, ∃ E : Arc.Ends n.toNumbersAlgebra.potential (OnePoint ℂ),
      n.data.realProjection j=n.J ∧ E.embed=sphereEmbed ∧ E.point=spherePoints j ∧
      E.height 0=((|(rawPhase n.data n.toNumbersAlgebra.potential n.J).im| : ℝ) : WithTop ℝ) ∧
      E.height 1=⊤ ∧ E.height 2=⊤ := by
  obtain ⟨hi,hband,hleft,hright,hq,hJ,hmark⟩ :=
    n.old_band_inputs hb
  obtain ⟨hHL,hHR⟩ := n.band_H_endpoints hi
  obtain ⟨hcL,hcR⟩ := n.simple_endpoints n.old hi
  exact n.toNumbersAlgebra.certificate.band_sphere_ends n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.potential_differentiable
    n.toNumbersAlgebra.phase_spec.2.2.1 (n.data.potential_I n.toNumbersAlgebra.phase)
    n.toNumbersAlgebra.phase_spec.2.1 n.toNumbersAlgebra.potential_derivative
    (n.data.potential_odd n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.2.2)
    n.N_degree n.discriminant_degree n.even_roots n.phase_infinity_mark n.H_roots_real
    hi hHL hHR hcL hcR hband hleft hright hq hJ hmark

#print axioms phase_infinity_mark
#print axioms rawTrace_infinity_limits
#print axioms real_signs
#print axioms old_band_inputs
#print axioms sphere_ends
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
