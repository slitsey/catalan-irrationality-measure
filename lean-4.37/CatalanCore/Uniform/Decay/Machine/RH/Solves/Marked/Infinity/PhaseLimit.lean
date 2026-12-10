module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Phase

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Bornology CatalanMeasure.Parametric

noncomputable def reflection (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else star (f (star z))

theorem tendsto_reflection {f : ℂ → ℂ} {a : ℝ}
    (hf : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (a : ℂ))) :
    Tendsto (reflection f) (cobounded ℂ) (𝓝 (a : ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hf ε hε
  simp only [eventually_inf_principal] at he
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp he
  change ∀ z : ℂ, R ≤ ‖z‖ → 0 ≤ z.im → dist (f z) (a : ℂ) < ε at hR
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop R)] with z hz
  by_cases hi : 0 ≤ z.im
  · simpa only [reflection, if_pos hi] using hR z hz hi
  · have hsz : R ≤ ‖star z‖ := by simpa only [norm_star] using hz
    have hsi : 0 ≤ (star z : ℂ).im := by
      simpa only [Complex.star_def, Complex.conj_im] using neg_nonneg.mpr (le_of_not_ge hi)
    have hh := hR (star z) hsz hsi
    have hs : star (a : ℂ) = (a : ℂ) := by apply Complex.ext <;> simp
    have hd : dist (star (f (star z))) (a : ℂ) = dist (f (star z)) (a : ℂ) := by
      rw [dist_eq_norm, dist_eq_norm]
      calc
        ‖star (f (star z)) - (a : ℂ)‖ = ‖star (f (star z) - (a : ℂ))‖ := by rw [star_sub, hs]
        _ = _ := norm_star _
    simpa only [reflection, if_neg hi, hd] using hh

def sheetPower (a : Fin 4) : ℤ := (![1, 0, 0, -1] : Fin 4 → ℤ) a

theorem phase_remainder_limit {P : Parameters} (C : Curve P) (a : Fin 4) :
    Tendsto (fun z : ℂ => phase C a z - (sheetPower a : ℂ) * Complex.log z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (C.l a : ℂ)) := by
  let f : ℂ → ℂ := fun z => C.g a z - (sheetPower a : ℂ) * Complex.log z
  have hf : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (C.l a : ℂ)) := by
    have hg := C.g_infty a
    fin_cases a <;> simpa [f, sheetPower] using hg
  apply ((tendsto_reflection hf).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)).congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have harg : z.arg ≠ Real.pi := fun he => hz (Complex.arg_eq_pi_iff.mp he).2
  have hlog := Complex.log_conj z harg
  change Complex.log (star z) = star (Complex.log z) at hlog
  have hlog' : (starRingEnd ℂ) (Complex.log ((starRingEnd ℂ) z)) = Complex.log z := by
    change star (Complex.log (star z)) = Complex.log z
    rw [hlog, star_star]
  unfold reflection phase
  split_ifs with hi
  · rfl
  · fin_cases a <;> simp [f, sheetPower, hlog', star_sub, star_mul]

def nominalPower (P : Parameters) (j : ℕ) (a : Fin 4) : ℤ := ((P.n0 * j : ℕ) : ℤ) * sheetPower a

noncomputable def normalizedExponential {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) (z : ℂ) : ℂ :=
  exponential C j a z * z ^ (-nominalPower P j a)

theorem normalizedExponential_eq {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4)
    {z : ℂ} (hz : z ≠ 0) : normalizedExponential C j a z =
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * (phase C a z - (sheetPower a : ℂ) * Complex.log z)) := by
  have hc : (((P.n0 * j : ℝ) : ℂ) * ((sheetPower a : ℂ) * Complex.log z)) =
      (nominalPower P j a : ℂ) * Complex.log z := by
    unfold nominalPower
    push_cast
    ring
  rw [mul_sub, hc, Complex.exp_sub, Complex.exp_intCast_mul, Complex.exp_log hz]
  unfold normalizedExponential exponential
  rw [div_eq_mul_inv, _root_.zpow_neg]

theorem normalizedExponential_limit {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) :
    Tendsto (normalizedExponential C j a)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (Complex.exp (((P.n0 * j : ℝ) : ℂ) * (C.l a : ℂ)))) := by
  have ht := Complex.continuous_exp.continuousAt.tendsto.comp
    ((phase_remainder_limit C a).const_mul (((P.n0 * j : ℝ) : ℂ)))
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  exact (normalizedExponential_eq C j a (by intro he; apply hz; simp [he])).symm

#print axioms normalizedExponential_limit

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
