module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryOuterLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryOuterPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryPair

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Bornology Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_outer_interval_swap_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (I : Fin 9) (hI : I=1 ∨ I=7) {x : ℝ} (hx : x ∈ e.interval I) (k : Fin 4) :
    (starRingEnd ℂ) (boundaryValue (y k) x)=boundaryValue (y (Ends.sheet I k)) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  let J : Fin 9 := if I=1 then 0 else 8
  let a : ℝ := if I=1 then e.uL else e.m₂
  have hJa : (J=0 ∧ a=e.uL) ∨ (J=8 ∧ a=e.m₂) := by
    rcases hI with rfl|rfl <;> simp [J,a]
  obtain ⟨L,hL,hsimple⟩ := boundary_outer_endpoint_limits_core h hra hrq hri hinfty J a hJa
  have hr1 := simple_upper_limit_real_near d (hL 1).2.2 (hL 1).1
    (hsimple 1 (Or.inl rfl)) (hL 1).2.1 (hrq 1)
  have hr3 := simple_upper_limit_real_near d (hL 3).2.2 (hL 3).1
    (hsimple 3 (Or.inr rfl)) (hL 3).2.1 (hrq 3)
  haveI : NeBot (𝓝[e.interval I] a) := by
    rcases hI with rfl|rfl
    · exact left_nhdsWithin_Ioo_neBot ho0
    · exact right_nhdsWithin_Ioo_neBot ho7
  have hmem : ∀ᶠ s : ℝ in 𝓝[e.interval I] a, s ∈ e.interval I := self_mem_nhdsWithin
  obtain ⟨s,hs,hs1,hs3⟩ := (hmem.and ((hr1.and hr3).filter_mono nhdsWithin_le_nhds)).exists
  have hzero : ∀ t ∈ e.interval I, t ≠ 0 := by
    intro t ht
    rcases hI with rfl|rfl
    · change e.uL<t ∧ t< -1 at ht; linarith
    · change e.m₁<t ∧ t<e.m₂ at ht; linarith
  have hnode : ∀ t ∈ e.interval I, t ≠ d.ca := by
    intro t ht he
    have hfour := node_in_interval_four e d.ca h.ca_between I (he ▸ ht)
    rcases hI with rfl|rfl <;> norm_num at hfour
  have hcount := Marked.boundary_real_index_count h y hra hrq hri I hs (hzero s hs) (hnode s hs)
  have htwo : Set.ncard {i : Fin 4 | (boundaryValue (y i) s).im=0}=2 := by
    rcases hI with rfl|rfl <;> exact hcount
  have hpair := conjugate_pair_zero_two_of_two_real (fun i => boundaryValue (y i) s)
    (fun i => (boundary_conjugate_index_core h y hra hrq hri I hs (hzero s hs) (hnode s hs) i).exists)
    hs1 hs3 htwo
  have hsub : e.interval I ⊆ e.interval I ∩ {t : ℝ | t ≠ 0} := fun t ht => ⟨ht,hzero t ht⟩
  have hopen : IsOpen (e.interval I) := by rcases hI with rfl|rfl <;> exact isOpen_Ioo
  have hconn : IsPreconnected (e.interval I) := by rcases hI with rfl|rfl <;> exact isPreconnected_Ioo
  have hperm : Ends.sheet I=Equiv.swap (0 : Fin 4) 2 := by rcases hI with rfl|rfl <;> rfl
  rw [starRingEnd_apply,hperm]
  exact boundary_pair_on_connected_interval_core h hra hrq hri I hopen hconn hsub k ((Equiv.swap 0 2) k)
    hs (hnode s hs) (hpair k) x hx

theorem boundary_outer_interval_swap {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) (hI : I=1 ∨ I=7) {x : ℝ} (hx : x ∈ e.interval I) (k : Fin 4) :
    (starRingEnd ℂ) (boundaryValue (y k) x)=boundaryValue (y (Ends.sheet I k)) x :=
  boundary_outer_interval_swap_core h hy.analytic hy.quartic hy.injective hy.mark_infty I hI hx k

#print axioms boundary_outer_interval_swap

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
