module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Differential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Bridge
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
open Set Filter Topology
open CoverAux

/-- The marked second primitive inherits the potential's deck oddness.
Its constant is fixed at the deck-fixed tip i. -/
theorem complexV_deck (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hodd : ∀ w ∈ upper, Trace.potential ξ η charges (deck w) = -Trace.potential ξ η charges w) :
    ∀ w ∈ upper, Primitive.complexV ξ η charges (deck w) = -Primitive.complexV ξ η charges w := by
  let G : ℂ → ℂ := fun w => Primitive.complexV ξ η charges (deck w)+Primitive.complexV ξ η charges w
  have hG : ∀ w ∈ upper, HasDerivAt G 0 w := by
    intro w hw
    have hd := ((Primitive.complexV_hasDerivAt ξ η charges hη (deck_mem_upper hw)).comp w
      (hasDerivAt_deck hw)).fun_add (Primitive.complexV_hasDerivAt ξ η charges hη hw)
    have hp : Primitive.projectionDerivative η (deck w)*(w⁻¹)^2 = Primitive.projectionDerivative η w := by
      unfold Primitive.projectionDerivative deck
      simp only [inv_neg,inv_inv,neg_sq]
      field_simp [upper_ne_zero hw]
      <;> ring
    change HasDerivAt (fun w => Primitive.complexV ξ η charges (deck w)+Primitive.complexV ξ η charges w) 0 w
    convert hd using 1 <;> first | rfl | (rw [hodd w hw,mul_assoc,hp]; ring)
  have hc : DifferentiableOn ℂ G upper := fun w hw => (hG w hw).differentiableAt.differentiableWithinAt
  have hz : upper.EqOn (deriv G) 0 := fun w hw => (hG w hw).deriv
  intro w hw
  have he := upper_open.is_const_of_deriv_eq_zero upper_convex.isPreconnected hc hz hw I_mem_upper
  have hi : G Complex.I = 0 := by simp [G]
  rw [hi] at he
  exact eq_neg_of_add_eq_zero_left he

/-- Cover's odd marked potential is the explicit Trace potential. -/
theorem complexV_deck_of_cover (d : CoverAux.Data) (charges : List (ℝ × ℝ))
    (hη : 0 < d.η) (hm : Trace.Moments d.ξ d.η charges) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (heq : upper.EqOn Θ (Trace.phase d.ξ d.η charges))
    (hΘodd : ∀ w ∈ upper, Θ (deck w) = -Θ w) :
    ∀ w ∈ upper, Primitive.complexV d.ξ d.η charges (deck w) = -Primitive.complexV d.ξ d.η charges w := by
  have he := Trace.cover_potential_eq_explicit d charges hη hm hΘ heq
  apply complexV_deck d.ξ d.η charges hη
  intro w hw
  rw [← he (deck_mem_upper hw),← he hw]
  exact d.potential_odd hΘ hΘodd w hw

/-- Reverse a finite positive-height LevelArc and apply the deck: the
physical projection is unchanged, and W now rises from -iT to zero. -/
theorem reversed_deck_derivative {W : ℂ → ℂ} {γ : ℝ → ℂ} {T t : ℝ}
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hu : ∀ r ∈ Ioo (0:ℝ) T, γ r ∈ upper)
    (hlevel : ∀ r ∈ Ioo (0:ℝ) T, W (γ r) = (r:ℂ)*Complex.I)
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun r => W (deck (γ (T-r)))) Complex.I t := by
  have he : (fun r => W (deck (γ (T-r)))) =ᶠ[𝓝 t]
      (fun r : ℝ => ((r-T:ℝ):ℂ)*Complex.I) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hTr : T-r ∈ Ioo (0:ℝ) T := by constructor <;> linarith [hr.1,hr.2]
    change W (deck (γ (T-r))) = ((r-T:ℝ):ℂ)*Complex.I
    rw [hodd _ (hu _ hTr),hlevel _ hTr]
    push_cast
    ring
  have hd : HasDerivAt (fun r : ℝ => ((r-T:ℝ):ℂ)*Complex.I) Complex.I t := by
    convert (((hasDerivAt_id t).sub_const T).ofReal_comp.mul_const Complex.I) using 1 <;>
      first | rfl | simp only [id_eq,Complex.ofReal_one,one_mul]
  exact hd.congr_of_eventuallyEq he

#print axioms complexV_deck
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
