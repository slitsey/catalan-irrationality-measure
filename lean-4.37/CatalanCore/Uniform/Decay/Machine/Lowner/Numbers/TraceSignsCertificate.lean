module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSignsCells
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSignsAlgebra
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
open Set Filter Topology Complex Band CoverAux
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}
noncomputable def cuts (n : NumbersAlgebra D) : Finset ℝ := by
  classical
  exact realTracePoints n.data ∪ {n.old.1,n.old.2,n.probe.1,n.probe.2}
 theorem regular_of_not_cuts (n : NumbersAlgebra D) {x : ℝ} (hx : x∉cuts n) :
    x∉realTracePoints n.data := by
  classical
  intro hh
  exact hx (Finset.mem_union_left _ hh)
 theorem band_ends_mem_cuts (n : NumbersAlgebra D) {iv : ℝ × ℝ} (hi : iv∈n.intervals) :
    iv.1∈cuts n ∧ iv.2∈cuts n := by
  classical
  have hh := n.certificate.endpoint_roots hi
  constructor <;> simp [cuts,realTracePoints,hh.1,hh.2]
 theorem cell_band_iff (n : NumbersAlgebra D) {p : Finset ℝ} {x y : ℝ}
    (hx : x∈openCell (cuts n) p) (hy : y∈openCell (cuts n) p)
    {iv : ℝ × ℝ} (hi : iv∈n.intervals) : x∈Icc iv.1 iv.2 ↔ y∈Icc iv.1 iv.2 := by
  have he := band_ends_mem_cuts n hi
  have hl := openCell_compare hx hy he.1
  have hr := openCell_compare hx hy he.2
  have hxl : x≠iv.1 := by intro hh; exact hx.2 (hh ▸ he.1)
  have hxr : x≠iv.2 := by intro hh; exact hx.2 (hh ▸ he.2)
  have hyl : y≠iv.1 := by intro hh; exact hy.2 (hh ▸ he.1)
  have hyr : y≠iv.2 := by intro hh; exact hy.2 (hh ▸ he.2)
  constructor
  · intro h
    exact ⟨(hl.2.mp (lt_of_le_of_ne h.1 (Ne.symm hxl))).le,
      (hr.1.mp (lt_of_le_of_ne h.2 hxr)).le⟩
  · intro h
    exact ⟨(hl.2.mpr (lt_of_le_of_ne h.1 (Ne.symm hyl))).le,
      (hr.1.mpr (lt_of_le_of_ne h.2 hyr)).le⟩

 theorem phase_re_ne_zero (n : NumbersAlgebra D) {x : ℝ}
    (hx : x∉realTracePoints n.data) (hout : ∀ iv∈n.intervals,x∉Icc iv.1 iv.2) :
    (rawPhase n.data n.phase x).re≠0 := by
  intro hz
  have hd : deriv (rawTrace n.data n.potential) x=0 := by
    change deriv (fun r => (rawPhase n.data n.potential r).re) x=0
    have hdv : HasDerivAt (fun r => (rawPhase n.data n.potential r).re)
        (rawPhase n.data n.phase x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (n.potential_trace_derivative_regular x hx)
    exact hdv.deriv.trans hz
  have hc := (rawTraceCatalogue n.data n.certificate n.admissible n.endpoints_uncharged
    n.phase_spec.1 n.potential_differentiable n.phase_spec.2.1 n.potential_derivative).stationary x hd
  rcases hc with hh|⟨iv,hi,hxi⟩
  · exact hx hh
  · exact hout iv hi hxi

/-- Only finitely many algebraic radical products are tested. No phase or
potential integral is part of this orientation certificate. -/
def Certificate (n : NumbersAlgebra D) : Prop :=
  ∀ p∈patterns (cuts n), ∃ q : ℝ, q∈openCell (cuts n) p ∧
    ((∀ iv∈n.intervals,q∉Icc iv.1 iv.2) →
      (q<n.probe.1 → 0<radicalProduct n.data q) ∧
      (n.probe.2<q → radicalProduct n.data q<0))

 theorem orientation_of_certificate (n : NumbersAlgebra D) (hcert : Certificate n)
    {x : ℝ} (hx : x∉cuts n) (hout : ∀ iv∈n.intervals,x∉Icc iv.1 iv.2) :
    (x<n.probe.1 → 0<(rawPhase n.data n.phase x).re) ∧
    (n.probe.2<x → (rawPhase n.data n.phase x).re<0) := by
  classical
  obtain ⟨p,hp,hxp⟩ := exists_pattern hx
  obtain ⟨q,hqp,hcheck⟩ := hcert p hp
  have hqout : ∀ iv∈n.intervals,q∉Icc iv.1 iv.2 := by
    intro iv hi hh
    exact hout iv hi ((cell_band_iff n hxp hqp hi).mpr hh)
  have halg := phase_sign_algebra n (regular_of_not_cuts n hqp.2) hqout
  have hc := hcheck hqout
  have hcontinuous : ContinuousOn (fun r => (rawPhase n.data n.phase r).re) (openCell (cuts n) p) := by
    apply Complex.continuous_re.comp_continuousOn
    apply (rawPhase_continuousOn n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1).mono
    intro r hr
    have hh := realTracePoints_regular n.data n.admissible (regular_of_not_cuts n hr.2)
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hn : ∀ r∈openCell (cuts n) p,(rawPhase n.data n.phase r).re≠0 := by
    intro r hr
    apply phase_re_ne_zero n (regular_of_not_cuts n hr.2)
    intro iv hi hh
    exact hout iv hi ((cell_band_iff n hxp hr hi).mpr hh)
  have hconv := (openCell_convex (cuts n) p).isPreconnected
  constructor
  · intro hxa
    have hqa : q<n.probe.1 := (openCell_compare hxp hqp (by simp [cuts])).1.mp hxa
    exact positive_on_connected_of_nonzero hconv hcontinuous hn hqp (halg.1 (hc.1 hqa)) x hxp
  · intro hbx
    have hbq : n.probe.2<q := (openCell_compare hxp hqp (by simp [cuts])).2.mp hbx
    have hh := positive_on_connected_of_nonzero hconv hcontinuous.neg
      (fun r hr => neg_ne_zero.mpr (hn r hr)) hqp (neg_pos.mpr (halg.2 (hc.2 hbq))) x hxp
    exact neg_pos.mp hh
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.orientation_of_certificate
