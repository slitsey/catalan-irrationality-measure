module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryZeroOne

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_one_interval_swap {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {x : ℝ} (hx : x ∈ e.interval 5) (k : Fin 4) :
    (starRingEnd ℂ) (boundaryValue (y k) x) = boundaryValue (y (Ends.sheet 5 k)) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  letI : NeBot (𝓝[e.interval 5] (1 : ℝ)) := right_nhdsWithin_Ioo_neBot ho5
  have hmem : ∀ᶠ s : ℝ in 𝓝[e.interval 5] 1, s ∈ e.interval 5 := self_mem_nhdsWithin
  obtain ⟨s,hs,hpair⟩ := (hmem.and (boundary_one_pair_near h hy)).exists
  have hsub : e.interval 5 ⊆ e.interval 5 ∩ {u : ℝ | u ≠ 0} :=
    fun u hu => ⟨hu,(one_left_ordinary h hu).1⟩
  have hrel := boundary_pair_on_connected_interval h hy 5 isOpen_Ioo isPreconnected_Ioo hsub
    k ((Equiv.swap (0 : Fin 4) 1) k) hs (one_left_ordinary h hs).2 (hpair k)
  rw [starRingEnd_apply]
  change star (boundaryValue (y k) x) = boundaryValue (y ((Equiv.swap (0 : Fin 4) 1) k)) x
  exact hrel x hx

theorem boundary_zero_component_swap {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {J : Set ℝ} (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hJI : J ⊆ e.interval 3 ∩ {u : ℝ | u ≠ 0}) (h0 : NeBot (𝓝[J] (0 : ℝ)))
    {x : ℝ} (hx : x ∈ J) (k : Fin 4) :
    star (boundaryValue (y k) x) = boundaryValue (y ((Equiv.swap (0 : Fin 4) 1) k)) x := by
  letI := h0
  have hnear := (boundary_zero_pair_near h hy).filter_mono (nhdsWithin_mono 0 hJI)
  have hmem : ∀ᶠ s : ℝ in 𝓝[J] 0, s ∈ J := self_mem_nhdsWithin
  obtain ⟨s,hs,hpair⟩ := (hmem.and hnear).exists
  have hsca : s ≠ d.ca := by
    intro he
    have hi := node_in_interval_four e d.ca h.ca_between 3 (he ▸ (hJI hs).1)
    norm_num at hi
  exact boundary_pair_on_connected_interval h hy 3 hJ hconn hJI k ((Equiv.swap (0 : Fin 4) 1) k)
    hs hsca (hpair k) x hx

theorem boundary_zero_interval_swap {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {x : ℝ} (hx : x ∈ e.interval 3) (hx0 : x ≠ 0) (k : Fin 4) :
    (starRingEnd ℂ) (boundaryValue (y k) x) = boundaryValue (y (Ends.sheet 3 k)) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have hx' : e.cb<x ∧ x<e.s₁ := hx
  rw [starRingEnd_apply]
  change star (boundaryValue (y k) x) = boundaryValue (y ((Equiv.swap (0 : Fin 4) 1) k)) x
  rcases lt_or_gt_of_ne hx0 with hneg|hpos
  · have hsub : Ioo e.cb 0 ⊆ e.interval 3 ∩ {u : ℝ | u ≠ 0} := by
      intro u hu
      exact ⟨⟨hu.1,lt_trans hu.2 ho3⟩,ne_of_lt hu.2⟩
    exact boundary_zero_component_swap h hy isOpen_Ioo isPreconnected_Ioo hsub
      (right_nhdsWithin_Ioo_neBot ho2) ⟨hx'.1,hneg⟩ k
  · have hsub : Ioo 0 e.s₁ ⊆ e.interval 3 ∩ {u : ℝ | u ≠ 0} := by
      intro u hu
      exact ⟨⟨lt_trans ho2 hu.1,hu.2⟩,ne_of_gt hu.1⟩
    exact boundary_zero_component_swap h hy isOpen_Ioo isPreconnected_Ioo hsub
      (left_nhdsWithin_Ioo_neBot ho3) ⟨hpos,hx'.2⟩ k

#print axioms boundary_one_interval_swap
#print axioms boundary_zero_interval_swap

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

