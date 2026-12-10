module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSignsCertificate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSignsMonotone
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
open Set Filter Topology Complex Band CoverAux
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

private theorem interval_cases (n : NumbersAlgebra D) {iv : ℝ × ℝ} (hi : iv∈n.intervals) :
    iv=n.old ∨ iv=n.probe := by
  rw [n.interval_layout] at hi
  rcases List.mem_append.mp hi with hl|hr
  · by_cases hb : n.oldBand=true
    · exact Or.inl (by simpa [hb] using hl)
    · simp [hb] at hl
  · by_cases hb : n.openedProbe=true
    · exact Or.inr (by simpa [hb] using hr)
    · simp [hb] at hr

 theorem U_continuous (n : NumbersAlgebra D) : Continuous n.U :=
  Complex.continuous_re.comp n.potential_trace_continuous
 theorem U_derivative (n : NumbersAlgebra D) {x : ℝ} (hx : x∉cuts n) :
    HasDerivAt n.U (rawPhase n.data n.phase x).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (n.potential_trace_derivative_regular x (regular_of_not_cuts n hx))

 theorem old_plateau (n : NumbersAlgebra D) (hzero : n.U n.old.1=0) :
    ∀ x∈Icc n.old.1 n.old.2,n.U x=0 := by
  intro x hx
  cases hb : n.oldBand
  · have hh := n.old_point hb
    have he : x=n.old.1 := by linarith [hx.1,hx.2,hh.1,hh.2]
    simpa only [he] using hzero
  · have hi : n.old∈n.intervals := by rw [n.interval_layout]; simp [hb]
    have hh := n.certificate.rawTrace_constant n.admissible n.endpoints_uncharged n.phase_spec.1
      n.potential_differentiable n.phase_spec.2.1 n.potential_derivative hi x hx
    exact hh.trans hzero

 theorem probe_plateau (n : NumbersAlgebra D) :
    ∀ x∈Icc n.probe.1 n.probe.2,n.U x=n.U n.probe.1 := by
  intro x hx
  cases hb : n.openedProbe
  · have hh := (n.probe_closed hb).1
    have he : x=n.probe.1 := by linarith [hx.1,hx.2]
    rw [he]
  · have hi : n.probe∈n.intervals := by rw [n.interval_layout]; simp [hb]
    exact n.certificate.rawTrace_constant n.admissible n.endpoints_uncharged n.phase_spec.1
      n.potential_differentiable n.phase_spec.2.1 n.potential_derivative hi x hx

private theorem outside_bands_left (n : NumbersAlgebra D) {x : ℝ} (hx : x<n.old.1) :
    ∀ iv∈n.intervals,x∉Icc iv.1 iv.2 := by
  intro iv hi hh
  rcases interval_cases n hi with rfl|rfl
  · linarith [hh.1]
  · linarith [hh.1,n.old_order,n.old_negative,n.probe_order.1]
private theorem outside_bands_middle (n : NumbersAlgebra D) {x : ℝ}
    (hx : x∈Ioo n.old.2 n.probe.1) : ∀ iv∈n.intervals,x∉Icc iv.1 iv.2 := by
  intro iv hi hh
  rcases interval_cases n hi with rfl|rfl <;> linarith [hh.1,hh.2,hx.1,hx.2]
private theorem outside_bands_right (n : NumbersAlgebra D) {x : ℝ} (hx : n.probe.2<x) :
    ∀ iv∈n.intervals,x∉Icc iv.1 iv.2 := by
  intro iv hi hh
  rcases interval_cases n hi with rfl|rfl
  · linarith [hh.2,n.old_negative,n.probe_order.1,n.probe_order.2.1]
  · linarith [hh.2]

/-- N2 follows from finite algebraic orientation, one old zero and the positive
limiting level. No values at any head, node, H zero or N zero are required. -/
 theorem real_signs (n : NumbersAlgebra D) (hc : Certificate n) (hzero : n.U n.old.1=0)
    {L : ℝ} (hL : 0<L) (hlim : Tendsto n.U atTop (𝓝 L)) :
    (∀ x,x<n.old.1 → n.U x<0) ∧ (∀ x∈Icc n.old.1 n.old.2,n.U x=0) ∧
      (∀ x,n.old.2<x → 0<n.U x) := by
  have hra : n.old.2<n.probe.1 := n.old_negative.trans n.probe_order.1
  have hh := signs_of_two_plateaus (cuts n) (U_continuous n) n.old_order hra n.probe_order.2.1
    (old_plateau n hzero) (probe_plateau n) hL hlim
    (by
      intro x hx hxc
      exact ⟨_,(orientation_of_certificate n hc hxc (outside_bands_left n hx)).1
        (hx.trans_le n.old_order |>.trans hra),U_derivative n hxc⟩)
    (by
      intro x hx hxc
      exact ⟨_,(orientation_of_certificate n hc hxc (outside_bands_middle n hx)).1 hx.2,U_derivative n hxc⟩)
    (by
      intro x hx hxc
      exact ⟨_,((orientation_of_certificate n hc hxc (outside_bands_right n hx)).2 hx).le,U_derivative n hxc⟩)
  exact ⟨hh.1,old_plateau n hzero,hh.2⟩

/-- N4 probe comparisons require no potential values beyond the probe's level. -/
 theorem probe_max (n : NumbersAlgebra D) (hc : Certificate n) :
    ∀ x∈Icc (0 : ℝ) 1,n.U x≤n.U n.probe.1 := by
  apply probe_max_of_two_plateaus (cuts n) (U_continuous n) n.probe_order.1.le
    n.probe_order.2.1 n.probe_order.2.2.le (probe_plateau n)
  · intro x hx hxc
    have hmid : x∈Ioo n.old.2 n.probe.1 := ⟨n.old_negative.trans hx.1,hx.2⟩
    exact ⟨_,((orientation_of_certificate n hc hxc (outside_bands_middle n hmid)).1 hx.2).le,U_derivative n hxc⟩
  · intro x hx hxc
    exact ⟨_,((orientation_of_certificate n hc hxc (outside_bands_right n hx.1)).2 hx.1).le,U_derivative n hxc⟩

 theorem trace_points (n : NumbersAlgebra D) (hc : Certificate n) (hzero : n.U n.old.1=0)
    {L : ℝ} (hL : 0<L) (hlim : Tendsto n.U atTop (𝓝 L)) :
    ∀ x∈realTracePoints n.data,(x<n.old.1 → n.U x<0) ∧ (n.old.2<x → 0<n.U x) := by
  have hs := real_signs n hc hzero hL hlim
  exact fun x _ => ⟨hs.1 x,hs.2.2 x⟩
 theorem trace_bands (n : NumbersAlgebra D) (hc : Certificate n) (hzero : n.U n.old.1=0)
    {L : ℝ} (hL : 0<L) (hlim : Tendsto n.U atTop (𝓝 L)) :
    ∀ iv∈n.intervals,(iv.1<n.old.1 → n.U iv.1<0) ∧ (n.old.2< iv.2 → 0<n.U iv.1) := by
  have hs := real_signs n hc hzero hL hlim
  intro iv hi
  refine ⟨hs.1 iv.1,?_⟩
  intro hh
  rcases interval_cases n hi with he|he
  · subst iv
    exact (lt_irrefl _ hh).elim
  · subst iv
    exact hs.2.2 _ (n.old_negative.trans n.probe_order.1)
 theorem probe_finite (n : NumbersAlgebra D) (hc : Certificate n) :
    n.U 0≤n.U n.probe.1 ∧ n.U 1≤n.U n.probe.1 ∧
    (∀ x∈realTracePoints n.data,x∈Ioo (0 : ℝ) 1 → n.U x≤n.U n.probe.1) ∧
    (∀ iv∈n.intervals,(∃ x∈Ioo (0 : ℝ) 1,x∈Icc iv.1 iv.2) → n.U iv.1≤n.U n.probe.1) := by
  have hm := probe_max n hc
  refine ⟨hm 0 (by norm_num),hm 1 (by norm_num),(fun x _ hx => hm x (Ioo_subset_Icc_self hx)),?_⟩
  intro iv hi hinter
  rcases interval_cases n hi with he|he
  · subst iv
    obtain ⟨x,hx,hxi⟩ := hinter
    linarith [hx.1,hxi.2,n.old_negative]
  · subst iv
    exact le_rfl
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.real_signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.trace_points
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.trace_bands
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.probe_finite
