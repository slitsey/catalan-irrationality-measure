module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensBounds
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def local_upper_first_left {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ) (D : Lenses)
    (U V : Set ℂ) (hU : IsOpen U) (hUU : ∀ z ∈ U, 0 < z.im) (hUi : U ∉ cobounded ℂ)
    (hneg : ∀ z ∈ U, C.lensPhase z < 0)
    (hL : ∀ j t k o z, z ∈ U → lensMatrix P D j t k o z =
      1+single 1 0 (if z ∈ V then Beta.z₂ z^(2*(Beta.tuple P j o).g) else 0)) :
    FrozenLocal P C δ D U := by
  apply frozen_local_with_opening C δ D U hU (fun z hz => ne_of_gt (hUU z hz)) hUi (fun _ => 0) 1 0 (by norm_num)
    (fun j t k o z => if z ∈ V then Beta.z₂ z^(2*(Beta.tuple P j o).g) else 0)
  · intro j t k o z hz
    simpa using hL j t k o z hz
  · intro K hK hKU ε hε
    obtain ⟨c,hc,A,hA,hb⟩ := Seams.first_lens_negative_bound hP C hK
      (fun z hz => (hUU z (hKU hz).1).le) (fun z hz => hneg z (hKU hz).1)
    filter_upwards [exponential_eventually_small (A := A) hc hε] with j hj
    intro t ht k hk o z hz him
    by_cases hV : z ∈ V
    · rw [if_pos hV]
      have he := upper_first_entry_norm C j (hUU z (hKU hz).1) (Beta.z₂ z^(2*(Beta.tuple P j o).g)) 1
      simp only [mul_one,norm_one,one_mul] at he
      rw [he]
      exact (hb j o z hz).trans hj
    · simp only [if_neg hV,mul_zero,zero_mul,norm_zero]
      exact hε.le

noncomputable def local_upper_first_right {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ) (D : Lenses)
    (U V : Set ℂ) (hU : IsOpen U) (hUU : ∀ z ∈ U, 0 < z.im) (hUi : U ∉ cobounded ℂ)
    (hphase : ∀ z ∈ U, C.lensPhase z ≤ δ/(2*P.n0))
    (hL : ∀ j t k o z, z ∈ U → lensMatrix P D j t k o z =
      1+single 1 0 (if z ∈ V then Beta.z₂ z^(2*(Beta.tuple P j o).g)*k else 0)) :
    FrozenLocal P C δ D U := by
  apply frozen_local_with_opening C δ D U hU (fun z hz => ne_of_gt (hUU z hz)) hUi (fun _ => 0) 1 0 (by norm_num)
    (fun j t k o z => if z ∈ V then Beta.z₂ z^(2*(Beta.tuple P j o).g)*k else 0)
  · intro j t k o z hz
    simpa using hL j t k o z hz
  · intro K hK hKU ε hε
    obtain ⟨A,hA,hb⟩ := Seams.first_lens_suppressed_bound hP C hδ hK
      (fun z hz => (hUU z (hKU hz).1).le) (fun z hz => hphase z (hKU hz).1)
    filter_upwards [exponential_eventually_small (c := δ/2) (A := A) (half_pos hδ) hε] with j hj
    intro t ht k hk o z hz him
    by_cases hV : z ∈ V
    · rw [if_pos hV,upper_first_entry_norm C j (hUU z (hKU hz).1)]
      have hh := hb j k hk o z hz
      have hb' : ‖k‖*‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 z)-C.g 0 z))*Beta.z₂ z^(2*(Beta.tuple P j o).g)‖ ≤ A*Real.exp (-(δ/2)*j) := by
        simpa only [norm_mul,mul_assoc] using hh
      exact hb'.trans hj
    · simp only [if_neg hV,mul_zero,zero_mul,norm_zero]
      exact hε.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

