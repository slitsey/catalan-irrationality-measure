module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Pole
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.SheetReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def zeroResidue (P : Parameters) : Fin 4 → ℝ :=
  ![-AlgebraicData.a3 P, -AlgebraicData.a3 P, 0, -AlgebraicData.b1 P]

theorem zeroResidue_sheet (P : Parameters) (k : Fin 4) : zeroResidue P (Ends.sheet 3 k) = zeroResidue P k := by
  fin_cases k <;> simp [zeroResidue, Ends.sheet, Equiv.swap_apply_def]

theorem zero_pole {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4) :
    PoleAt (zeroResidue P k) 0 (y k) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := e.order
  let ρ := min (-e.cb) e.s₁ / 2
  have hmin : 0 < min (-e.cb) e.s₁ := lt_min (by linarith) h3
  have hρ : 0 < ρ := half_pos hmin
  have hρL : ρ < -e.cb := by dsimp [ρ]; linarith [min_le_left (-e.cb) e.s₁]
  have hρR : ρ < e.s₁ := by dsimp [ρ]; linarith [min_le_right (-e.cb) e.s₁]
  apply poleAt_of_reflected_residue hρ (zero_reflected_holo hy k hρL hρR)
  · simpa only [Complex.ofReal_zero, sub_zero, zeroResidue] using hy.mark_zero k
  · have ht := hy.mark_zero (Ends.sheet 3 k)
    change Tendsto (fun z : ℂ => z * y (Ends.sheet 3 k) z) _ (𝓝 ((zeroResidue P (Ends.sheet 3 k) : ℝ) : ℂ)) at ht
    rw [zeroResidue_sheet] at ht
    simpa only [Complex.ofReal_zero, sub_zero] using ht

theorem zero_fields {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    PoleAt (-(P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0) 0 (y 0) ∧
    PoleAt (-(P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0) 0 (y 1) ∧
    PoleAt 0 0 (y 2) ∧ PoleAt (-P.b0 / P.n0) 0 (y 3) := by
  have h0 := zero_pole hy 0
  have h1 := zero_pole hy 1
  have h2 := zero_pole hy 2
  have h3 := zero_pole hy 3
  change PoleAt (-AlgebraicData.a3 P) 0 (y 0) at h0
  change PoleAt (-AlgebraicData.a3 P) 0 (y 1) at h1
  change PoleAt 0 0 (y 2) at h2
  change PoleAt (-AlgebraicData.b1 P) 0 (y 3) at h3
  exact ⟨by simpa only [AlgebraicData.a3, neg_div] using h0,
    by simpa only [AlgebraicData.a3, neg_div] using h1, h2,
    by simpa only [AlgebraicData.b1, neg_div] using h3⟩

#print axioms zero_fields

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
