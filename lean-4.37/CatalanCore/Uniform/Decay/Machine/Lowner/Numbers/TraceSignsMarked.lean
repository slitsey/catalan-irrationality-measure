module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSigns
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
open Set Filter Topology Complex Band CoverAux
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

 theorem marked_limits (n : NumbersAlgebra D) (hm : n.phaseValue=(Real.pi : ℂ)*I) :
    Tendsto n.U atBot (𝓝 (-n.levelValue)) ∧ Tendsto n.U atTop (𝓝 n.levelValue) := by
  have hh := rawTrace_limits_of_N1 n.data n.admissible n.endpoints_uncharged
    n.N_degree n.discriminant_degree n.even_roots n.phase_spec.1 n.phase_spec.2.2.1 n.phase_spec.2.1
    n.potential_differentiable (n.data.potential_I n.phase) n.potential_derivative
    (n.data.potential_odd n.phase_spec.1 n.phase_spec.2.2.2) hm
  change Tendsto (fun x : ℝ => rawTrace n.data n.potential x) atBot (𝓝 (-n.levelValue)) ∧
    Tendsto (fun x : ℝ => rawTrace n.data n.potential x) atTop (𝓝 n.levelValue)
  simpa only [NumbersAlgebra.levelValue,levelInfinityValue,neg_neg] using hh

/-- The exact N2/N4 finite fields of Numbers, derived before Numbers exists. -/
structure FiniteChecks (n : NumbersAlgebra D) : Prop where
  trace_points : ∀ x∈realTracePoints n.data,(x<n.old.1 → n.U x<0) ∧ (n.old.2<x → 0<n.U x)
  trace_bands : ∀ iv∈n.intervals,(iv.1<n.old.1 → n.U iv.1<0) ∧ (n.old.2< iv.2 → 0<n.U iv.1)
  probe_zero : n.U 0≤n.U n.probe.1
  probe_one : n.U 1≤n.U n.probe.1
  probe_critical : ∀ x∈realTracePoints n.data,x∈Ioo (0 : ℝ) 1 → n.U x≤n.U n.probe.1
  probe_bands : ∀ iv∈n.intervals,(∃ x∈Ioo (0 : ℝ) 1,x∈Icc iv.1 iv.2) → n.U iv.1≤n.U n.probe.1

 theorem finiteChecks_of_certificate (n : NumbersAlgebra D) (hc : Certificate n)
    (hm : n.phaseValue=(Real.pi : ℂ)*I) (hL : 0<n.levelValue) (hzero : n.U n.old.1=0) :
    FiniteChecks n := by
  have hl := (marked_limits n hm).2
  obtain ⟨h0,h1,hp,hb⟩ := probe_finite n hc
  exact ⟨trace_points n hc hzero hL hl,trace_bands n hc hzero hL hl,h0,h1,hp,hb⟩

 theorem probe_bound_of_certificate (n : NumbersAlgebra D) (hc : Certificate n)
    {ρ : ℝ} (hρ : 2*n.U n.probe.1≤ρ) : ∀ x∈Icc (0 : ℝ) 1,2*n.U x≤ρ := by
  intro x hx
  exact (mul_le_mul_of_nonneg_left (probe_max n hc x hx) (by norm_num : (0 : ℝ)≤2)).trans hρ
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.finiteChecks_of_certificate
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.probe_bound_of_certificate
