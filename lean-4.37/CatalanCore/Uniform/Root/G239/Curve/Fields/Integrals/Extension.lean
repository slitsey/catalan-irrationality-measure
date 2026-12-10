module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.PoleForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.SheetForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem EndFields.corrected_square_chart {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (he : EndFields P e y) (hy : SheetFields P d e y)
    (x : ℝ) (k : Fin 4) : HasSquareChart (correctedSheet P y k) x := by
  by_cases hx0 : x=0
  · subst x; exact he.corrected_square_chart_zero k
  by_cases hx1 : x=1
  · subst x; exact he.corrected_square_chart_one k
  exact HasSquareChart.corrected_off_poles hx0 hx1 k (he.sheet_square_chart_off_poles hy hx0 hx1 k)

 theorem closedUpper_subset_closure_upper : {z : ℂ | 0 ≤ z.im} ⊆ closure {z : ℂ | 0 < z.im} := by
  intro z hz
  by_cases hzi : 0 < z.im
  · exact subset_closure hzi
  have him : z.im=0 := le_antisymm (not_lt.mp hzi) hz
  have hzeq : z=(z.re : ℂ) := by apply Complex.ext <;> simp [him]
  rw [hzeq]
  exact mem_closure_iff_nhdsWithin_neBot.mpr (upperReal_neBot z.re)

 theorem exists_continuous_corrected_primitives {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (he : EndFields P e y) :
    ∃ g : Fin 4 → ℂ → ℂ, (∀ k, ContinuousOn (g k) {z : ℂ | 0 ≤ z.im}) ∧
      ∀ k z, 0 < z.im → HasDerivAt (g k) (correctedSheet P y k z) z := by
  obtain ⟨g,hd⟩ := hy.corrected_primitives
  have hgc (k : Fin 4) : ContinuousOn (g k) {z : ℂ | 0 < z.im} :=
    fun z hz => (hd k z hz).continuousAt.continuousWithinAt
  let g' : Fin 4 → ℂ → ℂ := fun k => extendFrom {z : ℂ | 0 < z.im} (g k)
  have hlim (k : Fin 4) (z : ℂ) (hz : 0 ≤ z.im) :
      ∃ L, Tendsto (g k) (𝓝[{z : ℂ | 0 < z.im}] z) (𝓝 L) := by
    by_cases hzi : 0 < z.im
    · exact ⟨g k z,(hd k z hzi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    have him : z.im=0 := le_antisymm (not_lt.mp hzi) hz
    have hzeq : z=(z.re : ℂ) := by apply Complex.ext <;> simp [him]
    rw [hzeq]
    exact (he.corrected_square_chart hy z.re k).primitive_limit (hd k)
  have hc (k : Fin 4) : ContinuousOn (g' k) {z : ℂ | 0 ≤ z.im} :=
    continuousOn_extendFrom closedUpper_subset_closure_upper (hlim k)
  have heq (k : Fin 4) (z : ℂ) (hz : 0 < z.im) : g' k z=g k z := extendFrom_extends (hgc k) z hz
  refine ⟨g',hc,?_⟩
  intro k z hz
  apply (hd k z hz).congr_of_eventuallyEq
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt continuous_const continuous_im).mem_nhds hz
  filter_upwards [hnear] with w hw
  exact heq k w hw

#print axioms exists_continuous_corrected_primitives
end CatalanCore.Uniform.Root.G239.Curve
