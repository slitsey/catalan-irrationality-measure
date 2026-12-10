module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.ClosedUpperPaths
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

noncomputable def upperFold (z : ℂ) : ℂ := (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I

theorem continuous_upperFold : Continuous upperFold := by
  unfold upperFold
  fun_prop

theorem upperFold_eq {z : ℂ} (hz : 0 ≤ z.im) : upperFold z = z := by
  apply Complex.ext <;> simp [upperFold, abs_of_nonneg hz]

/-- A closed-upper negative path can be pushed into the open half plane,
while retaining both endpoints. -/
theorem exists_openUpper_path {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) {p q : ℂ}
    (hj : LipJoined {z : ℂ | 0 ≤ z.im ∧ G z < 0} p q) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (γ t) < 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im := by
  obtain ⟨K, f, hf, h0, h1, hU⟩ := hj
  let U : Set ℂ := {z | G (upperFold z) < 0}
  have hGc : Continuous (G ∘ upperFold) :=
    hc.comp_continuous continuous_upperFold (fun z => by simpa [upperFold] using abs_nonneg z.im)
  have hUopen : IsOpen U := hGc.isOpen_preimage _ isOpen_Iio
  have hsub : f '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    change G (upperFold (f t)) < 0
    rw [upperFold_eq (hU t ht).1]
    exact (hU t ht).2
  obtain ⟨δ, hδ, htube⟩ := (isCompact_Icc.image hf.continuous).exists_thickening_subset_open hUopen hsub
  let γ : ℝ → ℂ := fun t => f t + ((δ / 2 * t * (1 - t) : ℝ) : ℂ) * Complex.I
  have hfc : Continuous f := hf.continuous
  have hγc : Continuous γ := by dsimp [γ]; fun_prop
  have hγup (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (γ t).im := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hh := (hU t ht).1
    dsimp [γ]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    exact add_nonneg hh (by positivity)
  have hγneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : G (γ t) < 0 := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hdist : dist (γ t) (f t) < δ := by
      rw [dist_eq_norm]
      simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity : 0 < δ / 2), abs_of_nonneg ht0, abs_of_nonneg ht1]
      have hprod : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith
    have hm := htube (mem_thickening_iff.mpr ⟨f t, mem_image_of_mem f ht, hdist⟩)
    change G (upperFold (γ t)) < 0 at hm
    rwa [upperFold_eq (hγup t ht)] at hm
  refine ⟨γ, hγc, ?_, ?_, hγneg, ?_⟩
  · simpa [γ] using h0
  · simpa [γ] using h1
  · intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hh := (hU t ⟨ht.1.le, ht.2.le⟩).1
    dsimp [γ]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    exact add_pos_of_nonneg_of_pos hh (by positivity)

end CatalanCore.Uniform.Decay.Machine.RH


