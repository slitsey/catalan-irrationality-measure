module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Pairing
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnBounds

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Filter Topology Set

theorem columnDensity_b_identity {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ) (s : ℝ) :
    columnDensity p t k e s = (s : ℂ) * columnDensity (Move.b.step p) t k e s := by
  have hb : 1 ≤ p.b := hp.2.2.2.1
  have hbN := Int.toNat_of_nonneg (show 0 ≤ p.b by omega)
  have hbN' := Int.toNat_of_nonneg (show 0 ≤ p.b - 1 by omega)
  have hsucc : p.b.toNat = (p.b - 1).toNat + 1 := by omega
  have hr : rowCauchy (Move.b.step p) t k e s = rowCauchy p t k e s := rfl
  unfold columnDensity
  rw [hr, hsucc, pow_succ]
  simp only [Move.step, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem columnCauchy_b_identity {p : Tuple} (hp : p.Adm) (hm : (Move.b.step p).Adm)
    (t k : ℂ) (e : ℤ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g)
    {z : ℂ} (hz : z.im ≠ 0) :
    columnCauchy p t k e z = z * columnCauchy (Move.b.step p) t k e z +
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * moment (Move.b.step p) t k e 0 := by
  have hg := integrable_columnDensity hm t k e
    (by simpa only [Move.step] using he) (by simpa only [Move.step] using he')
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ) - z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using Complex.abs_im_le_norm ((s : ℂ) - z)
  have hmatch : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)),
      columnDensity p t k e s = ((s : ℂ) - 0) * columnDensity (Move.b.step p) t k e s := by
    exact ae_of_all _ (fun s => by simpa only [sub_zero] using columnDensity_b_identity hp t k e s)
  have hC := cauchyAlong_affine Complex.continuous_ofReal.aestronglyMeasurable hg 0 hmatch (abs_pos.mpr hz) hs
  have hmoment : (∫ s in Icc (0 : ℝ) 1, columnDensity (Move.b.step p) t k e s) =
      moment (Move.b.step p) t k e 0 := by
    simpa only [columnDensity, Nat.add_zero] using rowCauchy_moment hm t k e
      (by simpa only [Move.step] using he) (by simpa only [Move.step] using he') 0
  unfold columnCauchy
  rw [hC, hmoment, sub_zero]
  ring

theorem tendsto_columnCauchy_b_zero {p : Tuple} (hp : p.Adm) (hm : (Move.b.step p).Adm)
    (t k : ℂ) (e : ℤ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Tendsto (columnCauchy p t k e) (𝓝 (0 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 ((2 * Real.pi * Complex.I : ℂ)⁻¹ * moment (Move.b.step p) t k e 0)) := by
  have ht := columnCauchy_endpoint_pole_vanish hm t k e
    (by simpa only [Move.step] using he) (by simpa only [Move.step] using he')
    (c := 0) (Or.inr (Or.inl rfl))
  simp only [Complex.ofReal_zero, sub_zero] at ht
  have hh := ht.add_const ((2 * Real.pi * Complex.I : ℂ)⁻¹ * moment (Move.b.step p) t k e 0)
  simp only [zero_add] at hh
  apply hh.congr'
  change ∀ᶠ z : ℂ in (𝓝 (0 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
    z * columnCauchy (Move.b.step p) t k e z + _ = columnCauchy p t k e z
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => (columnCauchy_b_identity hp hm t k e he he' hz).symm)

#print axioms tendsto_columnCauchy_b_zero
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
