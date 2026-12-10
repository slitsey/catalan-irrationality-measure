module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryExtension
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.UpperFields

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Bornology Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem upper_fields_congr_on_upper {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y Y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (he : ∀ k z, 0 < z.im → Y k z = y k z) : UpperFields P d e Y := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro k z hz; rw [he k z hz]; exact hy.quartic k z hz
  · simpa only [he 0 d.w h.w_im,he 3 d.w h.w_im] using hy.node
  · intro k
    apply (hy.mark_infty k).congr'
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall (fun z hz => by
      change z*y k z=z*Y k z
      rw [he k z hz])
  · intro k
    apply (hy.mark_zero k).congr'
    apply eventually_nhdsWithin_iff.mpr
    exact Eventually.of_forall (fun z hz => by
      change z*y k z=z*Y k z
      rw [he k z hz])
  · intro k
    apply (hy.mark_one k).congr'
    apply eventually_nhdsWithin_iff.mpr
    exact Eventually.of_forall (fun z hz => by
      change (z-1)*y k z=(z-1)*Y k z
      rw [he k z hz])
  · intro k z hz
    apply (hy.analytic k z hz).congr
    filter_upwards [hU.mem_nhds hz] with t ht
    exact (he k t ht).symm
  · intro z hz hw i j hij
    apply hy.injective z hz hw
    simpa only [he i z hz,he j z hz] using hij

def BoundaryConjugation (e : Ends) (y : Fin 4 → ℂ → ℂ) : Prop :=
  ∀ I, ∀ x ∈ e.interval I, x ≠ 0 → ∀ k,
    (starRingEnd ℂ) (boundaryValue (y k) x) = boundaryValue (y (Ends.sheet I k)) x

theorem complete_boundary_from_conjugation {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (hconj : BoundaryConjugation e y) :
    SheetFields P d e (fun k => upperExtension (y k)) := by
  have hY : UpperFields P d e (fun k => upperExtension (y k)) :=
    upper_fields_congr_on_upper h hy (fun k z hz => upperExtension_upper (y k) hz)
  refine ⟨hY.quartic,hY.node,hY.mark_infty,hY.mark_zero,hY.mark_one,?_,?_⟩
  · intro k
    exact (hY.analytic k).differentiableOn
  · intro I x hx hx0 k
    refine ⟨upperExtension_real_germ h I hx hx0 (y k) (hy.analytic k) (hy.quartic k),?_⟩
    simpa only [upperExtension,Complex.ofReal_im,lt_self_iff_false,if_false,Complex.ofReal_re]
      using hconj I x hx hx0 k

#print axioms upper_fields_congr_on_upper
#print axioms complete_boundary_from_conjugation

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
