module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- A real point outside the closure of an opening avoids both reflected openings nearby. -/
theorem opening_absent_near {S : Set ℂ} {p : ℝ} (hp : (p : ℂ) ∉ closure S) :
    ∀ᶠ z in 𝓝 (p : ℂ), z ∉ S ∧ star z ∉ S := by
  have hs : ∀ᶠ z in 𝓝 (p : ℂ), z ∉ S := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with z hz
    exact fun hzS => hz (subset_closure hzS)
  have hstar : Tendsto (star : ℂ → ℂ) (𝓝 (p : ℂ)) (𝓝 (p : ℂ)) := by
    simpa using continuous_star.tendsto (p : ℂ)
  exact hs.and (hstar.eventually hs)

/-- All three band openings vanish in a fixed neighborhood of 0 or 1. -/
theorem lens_first_only_near_marked {P : Parameters} {C : Curve P} {δ : ℝ}
    {D : Lenses} (hD : D.Adapted C δ) (p : Fin 2) :
    ∀ᶠ z in 𝓝 (p.val : ℂ), ∀ j t k o, ∃ c : ℂ,
      lensMatrix P D j t k o z = 1 + Matrix.single (1 : Fin 4) (0 : Fin 4) c := by
  classical
  have hp0 : (0 : ℝ) ≤ p.val := Nat.cast_nonneg _
  have hp1 : (p.val : ℝ) ≤ 1 := by exact_mod_cast (show p.val ≤ 1 by omega)
  have hleft : (p.val : ℂ) ∉ closure D.rowLeft := by
    intro hp
    have hx := (hD.rowLeft_trace (p.val : ℝ)).mp hp
    have := hx.2
    linarith
  have hright : (p.val : ℂ) ∉ closure D.rowRight := by
    intro hp
    have hx := (hD.rowRight_trace (p.val : ℝ)).mp hp
    have hm : 1 < C.m₁ := C.order.2.2.2.2.2.2.1
    linarith [hx.1]
  have hcolumn : (p.val : ℂ) ∉ closure D.column := by
    intro hp
    have hx := (hD.column_trace (p.val : ℝ)).mp hp
    fin_cases p
    · have hs : 0 < C.s₁ := C.order.2.2.2.1
      norm_num at hx
      linarith [hx.1]
    · have hs : C.s₂ < 1 := C.order.2.2.2.2.2.1
      norm_num at hx
      linarith [hx.2]
  have hL := opening_absent_near hleft
  have hR := opening_absent_near hright
  have hC := opening_absent_near hcolumn
  filter_upwards [hL, hR, hC] with z hzL hzR hzC
  intro j t k o
  have hsL : (starRingEnd ℂ) z ∉ D.rowLeft := hzL.2
  have hsR : (starRingEnd ℂ) z ∉ D.rowRight := hzR.2
  have hsC : (starRingEnd ℂ) z ∉ D.column := hzC.2
  refine ⟨Beta.z₂ z ^ (2 * (Beta.tuple P j o).g) *
    (if z ∈ D.left then 1 else if z ∈ D.right then k else 0), ?_⟩
  simp [lensMatrix, signedOpening, hzL.1, hzL.2, hzR.1, hzR.2, hzC.1, hzC.2, hsL, hsR, hsC]

/-- Every lens factor leaves the fourth column unchanged. -/
theorem lens_fourth_column (P : Parameters) (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (z : ℂ) (Y : Mat) (r : Fin 4) :
    (Y * lensMatrix P D j t k o z) r 3 = Y r 3 := by
  have hcol (Z : Mat) (a b : Fin 4) (v : ℂ) (hb : b ≠ 3) :
      (Z * (1 + Matrix.single a b v)) r 3 = Z r 3 := by
    rw [Matrix.mul_add, Matrix.mul_one]
    simp [Matrix.mul_apply, Matrix.single_apply, hb]
  unfold lensMatrix
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hcol _ 3 2 _ (by decide), hcol _ 2 0 _ (by decide), hcol _ 1 0 _ (by decide)]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof


