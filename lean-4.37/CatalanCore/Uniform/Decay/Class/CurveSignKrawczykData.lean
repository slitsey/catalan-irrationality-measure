module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealEnclosure
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open scoped BigOperators

/-- Rational arithmetic data for a Krawczyk test. Residual and Jacobian entries
refer to the exact continuous normalization map. -/
structure KrawczykCert (n : ℕ) where
  centre : Fin n → ℚ
  radius : Fin n → ℚ
  preconditioner : Matrix (Fin n) (Fin n) ℚ
  leftInverse : Matrix (Fin n) (Fin n) ℚ
  residual : Fin n → RatInterval
  jacobian : Fin n → Fin n → RatInterval
  contraction : ℚ

noncomputable def KrawczykCert.realCentre {n : ℕ} (C : KrawczykCert n) : Fin n → ℝ :=
  fun i ↦ (C.centre i : ℝ)

/-- The closed parameter box, around the supplied centre with the supplied radii. -/
noncomputable def KrawczykCert.carrier {n : ℕ} (C : KrawczykCert n) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i - C.realCentre i| ≤ (C.radius i : ℝ)}

def KrawczykCert.defect {n : ℕ} (C : KrawczykCert n) (i : Fin n) : RatInterval :=
  RatInterval.sum fun k ↦ (C.residual k).scale (C.preconditioner i k)

def KrawczykCert.error {n : ℕ} (C : KrawczykCert n) (i j : Fin n) : RatInterval :=
  (RatInterval.point (if i = j then 1 else 0)).sub
    (RatInterval.sum fun k ↦ (C.jacobian k j).scale (C.preconditioner i k))

def KrawczykCert.rowBound {n : ℕ} (C : KrawczykCert n) (i : Fin n) : ℚ :=
  ∑ j, (C.error i j).magnitude * C.radius j / C.radius i

/-- Check the inverse identity, the strict Krawczyk row inclusions, and the
weighted contraction bound. The contraction bound is a rational witness. -/
def krawczykCheck {n : ℕ} (C : KrawczykCert n) : Bool :=
  ((List.finRange n).all fun i ↦
    (List.finRange n).all fun j ↦
      decide ((∑ k, C.leftInverse i k * C.preconditioner k j) = if i = j then 1 else 0)) &&
  decide (0 ≤ C.contraction ∧ C.contraction < 1) &&
  (List.finRange n).all fun i ↦
    decide (0 < C.radius i ∧ C.rowBound i ≤ C.contraction ∧
      (C.defect i).magnitude / C.radius i + C.rowBound i < 1)

/-- Recover the algebraic inverse identity and the exact rational row bounds. -/
theorem krawczykCheck_spec {n : ℕ} {C : KrawczykCert n}
    (checked : krawczykCheck C = true) :
    C.leftInverse * C.preconditioner = 1 ∧
      0 ≤ C.contraction ∧ C.contraction < 1 ∧
      ∀ i, 0 < C.radius i ∧ C.rowBound i ≤ C.contraction ∧
        (C.defect i).magnitude / C.radius i + C.rowBound i < 1 := by
  simp only [krawczykCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at checked
  obtain ⟨⟨entries, contraction⟩, rows⟩ := checked
  refine ⟨Matrix.ext ?_, contraction.1, contraction.2, rows⟩
  intro i j
  simpa only [Matrix.mul_apply, Matrix.one_apply] using entries i j

theorem KrawczykCert.defect_contains {n : ℕ} {C : KrawczykCert n} {f : Fin n → ℝ}
    (hf : ∀ k, (C.residual k).Contains (f k)) (i : Fin n) :
    (C.defect i).Contains (∑ k, (C.preconditioner i k : ℝ) * f k) :=
  RatInterval.contains_sum (fun k ↦ RatInterval.contains_scale (hf k) (C.preconditioner i k))

theorem KrawczykCert.error_contains {n : ℕ} {C : KrawczykCert n} {D : Fin n → Fin n → ℝ}
    (hD : ∀ i j, (C.jacobian i j).Contains (D i j)) (i j : Fin n) :
    (C.error i j).Contains ((if i = j then 1 else 0) -
      ∑ k, (C.preconditioner i k : ℝ) * D k j) := by
  rw [KrawczykCert.error]
  refine RatInterval.contains_sub ?_
    (RatInterval.contains_sum (fun k ↦ RatInterval.contains_scale (hD k j) (C.preconditioner i k)))
  by_cases h : i = j
  · simpa [h] using RatInterval.contains_point 1
  · simpa [h] using RatInterval.contains_point 0

end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.krawczykCheck_spec
