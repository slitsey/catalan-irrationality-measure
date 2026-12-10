module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryFiniteProfiles
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryProfilePair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryFour
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Zero

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_zero_pair_near {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) :
    ∀ᶠ x : ℝ in 𝓝[e.interval 3 ∩ {x : ℝ | x ≠ 0}] 0,
      ∀ k, star (boundaryValue (y k) x) = boundaryValue (y ((Equiv.swap (0 : Fin 4) 1) k)) x := by
  exact Marked.oneMatching_zero_pair_near h y hy.analytic hy.quartic hy.injective hy.mark_zero

theorem one_left_ordinary {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {x : ℝ} (hx : x ∈ e.interval 5) : x ≠ 0 ∧ x ≠ d.ca := by
  have hx' : e.s₂<x ∧ x<1 := hx
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  obtain ⟨hc0,hc1⟩ := h.ca_between
  constructor <;> intro he <;> linarith

theorem boundary_one_pair_near {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) :
    ∀ᶠ x : ℝ in 𝓝[e.interval 5] 1,
      ∀ k, star (boundaryValue (y k) x) = boundaryValue (y ((Equiv.swap (0 : Fin 4) 1) k)) x := by
  obtain ⟨_,_,hb,hh,_,_⟩ := residue_orders h
  have ha : (P.h0 : ℝ)/P.n0 ≠ 0 := ne_of_gt hh
  have hc : (P.h0 : ℝ)/P.n0 ≠ -b2 P := by intro he; linarith
  have hbc : (0 : ℝ) ≠ -b2 P := by intro he; linarith
  apply profiles_pair_eventually (fun x => x-1) (fun k x => boundaryValue (y k) x)
    ((P.h0 : ℝ)/P.n0) 0 (-b2 P) ha hc hbc (boundary_one_left_profiles h hy)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hx0,hxca⟩ := one_left_ordinary h hx
    intro i
    obtain ⟨j,hj,_⟩ := boundary_conjugate_index h hy 5 hx hx0 hxca i
    exact ⟨j,hj⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hx0,hxca⟩ := one_left_ordinary h hx
    exact boundary_real_indices_count h hy 5 hx hx0 hxca

#print axioms boundary_zero_pair_near
#print axioms boundary_one_pair_near

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
