module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.OpenedCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Factorization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator Classical

noncomputable def upperRemainder {P : Parameters} (C : Curve P) (D : Lenses)
    (j : ℕ) (t : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  let c := Beta.z₂ z ^ (2 * (Beta.tuple P j o).g)
  let r := if z ∈ D.rowLeft then -(rawRowWeight (Beta.tuple P j o) t false z)⁻¹ else 0
  outer C j z * (Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) * (outer C j z)⁻¹

/-- The complete upper normalized frame is the opened core times its small triangular factor. -/
theorem CurveData.upper_frame_factorization {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} {δ : ℝ} (X : CurveData C D) (hD : D.Adapted C δ) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.domain → 0 < z.im → ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P,
    X.actualFrame j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹ =
      matchingCore (offset P o) (Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩)
        (gapPhase C j) (decide (z ∈ D.rowLeft)) (P.n0*j : ℝ) (phaseRoot X.H z)
        (rowCoefficient (offset P o) X.H rootCoefficient z) (Beta.z₂ z) (Beta.sq z) *
        (1 + upperRemainder C D j t o z) := by
  filter_upwards [X.upper_opened_core hP] with z hcore hz him j t k o
  let p := Beta.tuple P j o
  let c := Beta.z₂ z ^ (2 * p.g)
  let r := if z ∈ D.rowLeft then -(rawRowWeight p t false z)⁻¹ else 0
  let M : Mat := X.gauge (P.n0*j : ℝ) (leftConstant C j) z *
    embed02 (scaledEdge (P.n0*j : ℝ) (phaseRoot X.H z) * activeWeight p
      (rowCoefficient p X.H rootCoefficient z) z) * spectatorWeight p z
  have hc : c ≠ 0 := zpow_ne_zero _ (Beta.z₂_ne_zero z)
  have hO := outer_unit C j z
  have hnorm : outer C j z * (1 + Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) *
      (outer C j z)⁻¹ = 1 + upperRemainder C D j t o z := by
    have hh := Matrix.mul_nonsing_inv (outer C j z) ((Matrix.isUnit_iff_isUnit_det _).mp hO)
    change _ = 1 + outer C j z * (Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) * (outer C j z)⁻¹
    rw [show (1 + Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹) : Mat) =
      1 + (Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) by abel]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hh]
  have hmain := hcore (X.domain_subset hz) him j t o
  change M * (1 + Matrix.single 2 0 r) * (outer C j z)⁻¹ = _ at hmain
  calc
    _ = M * decoupleInverse c * (1 + Matrix.single 1 0 c) * (1 + Matrix.single 2 0 r) * (outer C j z)⁻¹ := by
      rw [X.lensMatrix_upper hD j t k o hz him]
      dsimp only [CurveData.actualFrame, CurveData.frame, physicalFrame, rawFrame, M, p, c, r]
      simp only [Matrix.mul_assoc]
    _ = (M * (1 + Matrix.single 2 0 r) * (outer C j z)⁻¹) *
      (outer C j z * (1 + Matrix.single 0 1 ((2*c)⁻¹) - Matrix.single 2 1 (r * (2*c)⁻¹)) * (outer C j z)⁻¹) :=
      frame_uncoupling_factorization M (outer C j z) hO hc r
    _ = _ := by rw [hmain, hnorm]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
