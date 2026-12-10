module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ConvexTransport
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set

/-- A thickened cone whose real section is exactly the cleared crossing interval. -/
def coneTube (x B δ σ : ℝ) : Set ℂ := {z | |z.re - x| < δ + B * (σ * z.im)}

theorem coneTube_open (x B δ σ : ℝ) : IsOpen (coneTube x B δ σ) := by
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem coneTube_convex (x B δ σ : ℝ) : Convex ℝ (coneTube x B δ σ) := by
  let L : ℂ →ₗ[ℝ] ℝ := Complex.reLm - (B * σ) • Complex.imLm
  let M : ℂ →ₗ[ℝ] ℝ := -Complex.reLm - (B * σ) • Complex.imLm
  have he : coneTube x B δ σ = L ⁻¹' Iio (δ + x) ∩ M ⁻¹' Iio (δ - x) := by
    ext z
    simp only [coneTube, mem_setOf_eq, abs_lt, mem_inter_iff, mem_preimage, mem_Iio,
      L, M, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      smul_eq_mul]
    change (-(δ + B * (σ * z.im)) < z.re - x ∧ z.re - x < δ + B * (σ * z.im)) ↔
      (z.re - B * σ * z.im < δ + x ∧ -z.re - B * σ * z.im < δ - x)
    constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]
  rw [he]
  exact ((convex_Iio _).linear_preimage L).inter ((convex_Iio _).linear_preimage M)

theorem coneTube_real (x B δ σ t : ℝ) : (t : ℂ) ∈ coneTube x B δ σ ↔ |t - x| < δ := by
  simp [coneTube]

theorem mem_coneTube (x B δ σ : ℝ) (hδ : 0 < δ) {z : ℂ}
    (hz : |z.re - x| ≤ B * (σ * z.im)) : z ∈ coneTube x B δ σ := by
  dsimp [coneTube]
  linarith

theorem differentiableOn_coneTube {f : ℂ → ℂ} {x B δ σ : ℝ}
    (haxis : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ f z)
    (hnear : DifferentiableOn ℂ f (Metric.ball (x : ℂ) δ)) :
    DifferentiableOn ℂ f (coneTube x B δ σ) := by
  intro z hz
  by_cases him : z.im = 0
  · have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    have hz' : z ∈ Metric.ball (x : ℂ) δ := by
      rw [he, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      simpa [coneTube, him] using hz
    exact (hnear.differentiableAt (Metric.isOpen_ball.mem_nhds hz')).differentiableWithinAt
  · exact (haxis z him).differentiableWithinAt

end CatalanCore.Uniform.Decay.Machine.Lowner

