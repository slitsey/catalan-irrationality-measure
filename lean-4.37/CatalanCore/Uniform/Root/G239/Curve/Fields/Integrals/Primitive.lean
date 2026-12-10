module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import CatalanCore.Uniform.Decay.Machine.Lowner.ConvexTransport
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def correctedSheet (P : Parameters) (y : Fin 4 → ℂ → ℂ) (k : Fin 4) (z : ℂ) : ℂ :=
  y k z + (![
    (P.g0 / P.n0 : ℝ) / Beta.sq z - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
    -((P.g0 / P.n0 : ℝ) / Beta.sq z) - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
    0, (P.b0 / P.n0 : ℝ) / z + (P.q0 / P.n0 : ℝ) / (z - 1)] : Fin 4 → ℂ) k

 theorem SheetFields.correctedSheet_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4) :
    DifferentiableOn ℂ (correctedSheet P y k) {z : ℂ | 0 < z.im} := by
  have h0 (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := by
    intro he; subst z; simpa using hz
  have h1 (z : ℂ) (hz : 0 < z.im) : z-1 ≠ 0 := by
    intro he
    have he' : z=1 := sub_eq_zero.mp he
    subst z; simpa using hz
  have hs (z : ℂ) (hz : 0 < z.im) : Beta.sq z ≠ 0 := Beta.sq_ne_zero_offReal (ne_of_gt hz)
  have hz : DifferentiableOn ℂ (fun z : ℂ => z) {z : ℂ | 0 < z.im} := differentiableOn_id
  have hm : DifferentiableOn ℂ (fun z : ℂ => z-1) {z : ℂ | 0 < z.im} := hz.sub_const 1
  have hsq : DifferentiableOn ℂ Beta.sq {z : ℂ | 0 < z.im} :=
    Beta.differentiableOn_sq.mono (fun z hz => show z.im ≠ 0 from ne_of_gt hz)
  have hdiv0 (a : ℂ) : DifferentiableOn ℂ (fun z : ℂ => a/z) {z : ℂ | 0 < z.im} :=
    DifferentiableOn.div (differentiableOn_const a) hz h0
  have hdiv1 (a : ℂ) : DifferentiableOn ℂ (fun z : ℂ => a/(z-1)) {z : ℂ | 0 < z.im} :=
    DifferentiableOn.div (differentiableOn_const a) hm h1
  have hdivs (a : ℂ) : DifferentiableOn ℂ (fun z : ℂ => a/Beta.sq z) {z : ℂ | 0 < z.im} :=
    DifferentiableOn.div (differentiableOn_const a) hsq hs
  fin_cases k
  · convert (hy.y_holo 0).add
      (((hdivs (P.g0/P.n0 : ℝ)).sub (hdiv1 (P.h0/P.n0 : ℝ))).add
        (hdiv0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]
  · convert (hy.y_holo 1).add
      ((((hdivs (P.g0/P.n0 : ℝ)).neg).sub (hdiv1 (P.h0/P.n0 : ℝ))).add
        (hdiv0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]
  · convert hy.y_holo 2 using 1
    funext z
    simp [correctedSheet]
  · convert (hy.y_holo 3).add
      ((hdiv0 (P.b0/P.n0 : ℝ)).add (hdiv1 (P.q0/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]

 theorem SheetFields.corrected_primitives {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    ∃ g : Fin 4 → ℂ → ℂ, ∀ k z, 0 < z.im → HasDerivAt (g k) (correctedSheet P y k z) z := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  choose g hgl hgd using fun k =>
    CatalanCore.Uniform.Decay.Machine.Lowner.convex_primitive ho (convex_halfSpace_im_gt 0)
      (hy.correctedSheet_holo k)
  exact ⟨g,hgd⟩

#print axioms SheetFields.corrected_primitives
end CatalanCore.Uniform.Root.G239.Curve
