module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard
public import CatalanCore.Uniform.Decay.Machine.RH.Solves

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # G's decay: the statements

A design goes in, its curve is solved, its decay comes out. Every piece is proved.

1. `limit`            if the local solutions fit together in the limit, and the limit problem has only the zero solution, the true solutions are bounded
2. `rh_decay`         THE HARD THEOREM: bounds on single steps at easy weights give the decay
3. `airy`             the local solution at a simple end
4. `hardEdge`         the local solution at the hard edge
5. `limit_zero`       the limit problem has only the zero solution, for every `t` but one
6. `Beta.*`           a Beta determinant comes from a Riemann–Hilbert problem
7. `Curve.signs`, `Curve.lens`   the inequalities of the curve
8. `g239_curve`       G239's curve (in `Root/G239/Decay.lean`)

and, from 1 and 3 to 7, `curve_solves`: the curve of a Beta design solves its problem. `root` is proved here from 2, 6 and `curve_solves`.
-/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-! ## The root -/

private theorem sum_getD (l : List ℝ) : ∑ i ∈ Finset.range l.length, l[i]?.getD 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]; simp [← ih]

/-- **The root theorem.** A Beta design whose curve has rate at least `D` and reaches the disc `ρ` decays at rate `D` on that disc. (Sizes are counted in multiples of `stride`.) -/
theorem root {P : Parameters} (hP : Admissible P) {stride : ℕ} (hs : 0 < stride) (C : Curve P) {D ρ : ℝ} (hD : D * stride ^ 2 ≤ C.rate)
    (hρ : C.Reaches (ρ * stride)) : DecayBound (CatalanCore.GNV.gFamily P stride) id 2 D ρ := by
  intro ε hε
  have hs' : (0 : ℝ) < stride := Nat.cast_pos.2 hs
  have key := rh_decay (Beta.word P).length P.n0 (fun j i => Beta.D (Beta.tuple P j i)) (Beta.E P)
    (fun i => ((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0) (ρ * stride)
    (fun j t k => by rw [Beta.tuple_next hP]) (fun j t k => by simp only [Beta.E, Beta.D, zero_smul, add_zero]; rfl) (Beta.E_poly hP) (curve_solves hP C hρ) 1 (-5)
    (ε * stride ^ 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  refine ⟨stride * (N + 1), ?_⟩
  rintro M ⟨hM, j, rfl⟩ hle z hz
  have hj : N + 1 ≤ j := Nat.le_of_mul_le_mul_left hle hs
  have hj0 : 0 < j := by omega
  have hdiv : stride * j / stride = j := Nat.mul_div_cancel_left j hs
  simp only [id, Nat.cast_mul] at hz ⊢
  change ‖z - (OAI.InternalCatalan.catalan : ℂ)‖ ≤ _ at hz
  change ‖((deltaPoly P (stride * j / stride)).map (algebraMap ℚ ℂ)).eval z‖ ≤ _
  rw [hdiv, Beta.eval_deltaPoly_eq hP hj0]
  have hd : ‖z - (OAI.InternalCatalan.catalan : ℂ)‖ ≤ Real.exp (-(ρ * stride) * j) := by
    refine hz.trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ ε * (stride * j) := by positivity
    nlinarith
  refine (hN j (by omega) _ hd).trans (Real.exp_le_exp.2 ?_)
  have hsum : ∑ i ∈ Finset.range (Beta.word P).length, ((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 = -2 * C.rate := by
    have h := sum_getD ((Beta.word P).map fun m => P.n0 * C.exponent m)
    simp only [List.length_map, List.getElem?_map] at h
    rw [h, List.sum_map_mul_left, Curve.rate]
    ring
  rw [hsum]
  have hj2 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hD hj2]

end CatalanCore.Uniform.Decay.Machine.RH

