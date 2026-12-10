module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddBasis
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaParametricContact
public import OAI.NumberTheory.Catalan.Arithmetic.OddPrimeCentralZetaContraction
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial OAI.InternalCatalan CatalanMeasure.Parametric CatalanMeasure.GenD

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def betaLocalKernel (hp₂ : p ≠ 2) : PowerSeries (coefficientLocalRing p) :=
  PowerSeries.mk (fun d => ⟨centralCoeffKernel (d : ℤ),
    centralCoeffKernel_odd_prime_den_ne_zero hp₂ _⟩)

def betaLocalRoot (hp₂ : p ≠ 2) : PowerSeries (coefficientLocalRing p) :=
  (1-PowerSeries.X^2) * betaLocalKernel p hp₂

theorem betaLocalKernel_map (hp₂ : p ≠ 2) :
    PowerSeries.map (coefficientLocalRing p).subtype (betaLocalKernel p hp₂) = centralKernelSeries := by
  ext j
  simp [betaLocalKernel]

theorem betaLocalKernel_inverse (hp₂ : p ≠ 2) :
    betaLocalRoot p hp₂ * betaLocalKernel p hp₂ = 1 := by
  apply PowerSeries.map_injective (coefficientLocalRing p).subtype Subtype.val_injective
  simpa [betaLocalRoot, betaLocalKernel_map, mul_assoc, ← pow_two]
    using centralKernelSeries_inverse_square

theorem betaLocalRoot_sq (hp₂ : p ≠ 2) :
    (betaLocalRoot p hp₂)^2 = 1 - PowerSeries.X^2 := by
  calc
    _ = (1 - PowerSeries.X^2) * (betaLocalRoot p hp₂ * betaLocalKernel p hp₂) := by
      unfold betaLocalRoot
      ring
    _ = _ := by rw [betaLocalKernel_inverse, mul_one]

theorem betaLocalRoot_constant (hp₂ : p ≠ 2) :
    PowerSeries.constantCoeff (betaLocalRoot p hp₂) = 1 := by
  apply Subtype.ext
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (coefficientLocalRing p).subtype (PowerSeries.coeff 0 (betaLocalRoot p hp₂)) = 1
  rw [← PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [betaLocalRoot, betaLocalKernel_map]

def betaLocalPoly (Q : ℤ[X]) : PowerSeries (coefficientLocalRing p) :=
  (Q.map (Int.castRingHom (coefficientLocalRing p)) : (coefficientLocalRing p)[X])

theorem betaLocalPoly_map (Q : ℤ[X]) :
    PowerSeries.map (coefficientLocalRing p).subtype (betaLocalPoly p Q) = intPolynomialSeries Q := by
  ext j
  simp [betaLocalPoly, intPolynomialSeries]

/-- The original contact identity over the odd local coefficient
ring, in the square-root form used to coordinatize the Padé lattice. -/
theorem betaLocalContact {P : Parameters} {N r : ℕ} (hp₂ : p ≠ 2)
    (hg : 2*P.g N < P.n N) (hr : r < P.n N) :
    PowerSeries.X^(P.L N) ∣
      PowerSeries.X * betaLocalPoly p (CatalanMeasure.Parametric.rowP P N r) -
        betaLocalRoot p hp₂ * betaLocalPoly p (CatalanMeasure.Parametric.rowD P N r) := by
  let f := (coefficientLocalRing p).subtype
  let U := betaLocalPoly p (CatalanMeasure.Parametric.rowD P N r)
  let S := betaLocalPoly p (CatalanMeasure.Parametric.rowP P N r)
  let K := betaLocalKernel p hp₂
  let B := betaLocalRoot p hp₂
  have hc : PowerSeries.X^(P.L N) ∣ S * (PowerSeries.X*K) - U := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    apply (show Function.Injective f from Subtype.val_injective)
    rw [map_zero, ← PowerSeries.coeff_map]
    simp only [map_sub, map_mul, PowerSeries.map_X, S, U, K, f, betaLocalPoly_map, betaLocalKernel_map]
    rw [← contactSeries, sub_eq_zero, coeff_intPolynomialSeries,
      contactSeries_coeff_eq_sum _ (by unfold Parameters.H Parameters.C; omega : j < P.H N)]
    exact betaParametricContact hg hr hj
  have hm : PowerSeries.X^(P.L N) ∣ B*(S*(PowerSeries.X*K)-U) :=
    dvd_mul_of_dvd_right hc _
  have he : B*(S*(PowerSeries.X*K)-U) = PowerSeries.X*S - B*U := by
    calc
      _ = PowerSeries.X*S*(B*K) - B*U := by ring
      _ = _ := by rw [betaLocalKernel_inverse, mul_one]
  exact he ▸ hm

end

end CatalanCore.Uniform.Content.Generic.UR
