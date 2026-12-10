module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FrozenFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperEntries
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def local_upper_row {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ) (D : Lenses)
    (U V : Set ℂ) (hU : IsOpen U) (hUU : ∀ z ∈ U, 0 < z.im) (hUi : U ∉ cobounded ℂ)
    (e : ℝ) (he0 : e ≠ 0) (he1 : e ≠ 1) (hmeet : MeetAt (1/2) e (C.y 0) (C.y 2))
    (hbase : C.rowPhase e = 0) (hpos : ∀ z ∈ U, 0 < bandPhase C 0 2 e z)
    (right : Bool) (ρ : ℂ → ℂ)
    (hL : ∀ j t k o z, z ∈ U → lensMatrix P D j t k o z =
      (1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*ρ k))*
      (1+single 2 0 (if z ∈ V then -(rawRowWeight (Beta.tuple P j o) t right z)⁻¹ else 0))) :
    FrozenLocal P C δ D U := by
  apply frozen_local_with_opening C δ D U hU (fun z hz => ne_of_gt (hUU z hz)) hUi ρ 2 0 (by norm_num)
    (fun j t k o z => if z ∈ V then -(rawRowWeight (Beta.tuple P j o) t right z)⁻¹ else 0) hL
  intro K hK hKU ε hε
  obtain ⟨c,hc,A,hA,hb⟩ := row_opening_bound hP C e he0 he1 hmeet hbase K hK
    (fun z hz => hUU z (hKU hz).1) (fun z hz => hpos z (hKU hz).1)
  filter_upwards [exponential_eventually_small (A := A) hc hε] with j hj
  intro t ht k hk o z hz him
  by_cases hV : z ∈ V
  · rw [if_pos hV,upper_row_entry C j (hUU z (hKU hz).1),norm_neg]
    exact (hb j t ht right o z hz).trans hj
  · simp only [if_neg hV,mul_zero,zero_mul,norm_zero]
    exact hε.le

noncomputable def local_upper_column {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ) (D : Lenses)
    (U V : Set ℂ) (hU : IsOpen U) (hUU : ∀ z ∈ U, 0 < z.im) (hUi : U ∉ cobounded ℂ)
    (e : ℝ) (he : e ∈ Ioo (0 : ℝ) 1) (hmeet : MeetAt (1/2) e (C.y 2) (C.y 3))
    (hbase : C.colPhase e = 0) (hpos : ∀ z ∈ U, 0 < bandPhase C 2 3 e z)
    (ρ : ℂ → ℂ)
    (hL : ∀ j t k o z, z ∈ U → lensMatrix P D j t k o z =
      (1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*ρ k))*
      (1+single 3 2 (if z ∈ V then -(Seams.columnProduct (Beta.tuple P j o) z)⁻¹ else 0))) :
    FrozenLocal P C δ D U := by
  apply frozen_local_with_opening C δ D U hU (fun z hz => ne_of_gt (hUU z hz)) hUi ρ 3 2 (by norm_num)
    (fun j t k o z => if z ∈ V then -(Seams.columnProduct (Beta.tuple P j o) z)⁻¹ else 0) hL
  intro K hK hKU ε hε
  obtain ⟨c,hc,A,hA,hb⟩ := column_opening_bound hP C e he hmeet hbase K hK
    (fun z hz => hUU z (hKU hz).1) (fun z hz => hpos z (hKU hz).1)
  filter_upwards [exponential_eventually_small (A := A) hc hε] with j hj
  intro t ht k hk o z hz him
  by_cases hV : z ∈ V
  · rw [if_pos hV,upper_column_entry C j (hUU z (hKU hz).1),norm_neg]
    exact (hb j o z hz).trans hj
  · simp only [if_neg hV,mul_zero,zero_mul,norm_zero]
    exact hε.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
