module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Reflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def reflectedPair (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else star (g (star z))

theorem reflectedPair_upper (f g : ℂ → ℂ) {z : ℂ} (hz : 0 ≤ z.im) :
    reflectedPair f g z = f z := if_pos hz

theorem reflectedPair_lower (f g : ℂ → ℂ) {z : ℂ} (hz : z.im < 0) :
    reflectedPair f g z = star (g (star z)) := if_neg (not_le.mpr hz)

theorem reflectedPair_real_germ {f g F G : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ)) (hG : AnalyticAt ℂ G (x : ℂ))
    (hf : ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → f z = F z)
    (hg : ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → g z = G z)
    (hreal : ∀ᶠ u : ℝ in 𝓝 x, F u = star (G u)) :
    reflectedPair f g =ᶠ[𝓝 (x : ℂ)] F := by
  have he := Solves.Marked.analytic_germs_eq_of_real hF (Solves.Marked.reflected_germ_analytic hG)
    (by simpa only [Complex.star_def, Complex.conj_ofReal] using hreal)
  have ht : Tendsto (star : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using continuous_star.tendsto (x : ℂ)
  filter_upwards [hf, ht.eventually hg, he] with z hfz hgz hez
  by_cases hz : 0 ≤ z.im
  · exact reflectedPair_upper f g hz |>.trans (hfz hz)
  · rw [reflectedPair_lower f g (lt_of_not_ge hz), hez, hgz]
    simpa using (neg_nonneg.mpr (le_of_not_ge hz))

theorem sheet_reflected_analytic {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (I : Fin 9)
    {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k : Fin 4) :
    AnalyticAt ℂ (reflectedPair (y k) (y (Ends.sheet I k))) (x : ℂ) := by
  obtain ⟨F,hF,hf⟩ := (hy.y_real I x hx hx0 k).1
  obtain ⟨G,hG,hg⟩ := (hy.y_real I x hx hx0 (Ends.sheet I k)).1
  have hopen : IsOpen (e.interval I) := by
    fin_cases I <;> simp only [Ends.interval, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      first | exact isOpen_Iio | exact isOpen_Ioo | exact isOpen_Ioi
  have hnear : ∀ᶠ u : ℝ in 𝓝 x, u ∈ e.interval I ∧ u ≠ 0 :=
    by
      filter_upwards [hopen.mem_nhds hx, isOpen_ne.mem_nhds hx0] with u hu hu0
      exact ⟨hu, hu0⟩
  have hreal : ∀ᶠ u : ℝ in 𝓝 x, F u = star (G u) := by
    filter_upwards [hnear, (Complex.continuous_ofReal.tendsto x).eventually hf,
      (Complex.continuous_ofReal.tendsto x).eventually hg] with u hu hfu hgu
    rw [← hfu (by simp), ← hgu (by simp)]
    have hh := (hy.y_real I u hu.1 hu.2 k).2
    have hh' := congrArg star hh
    simpa only [star_star, starRingEnd_apply] using hh'
  exact hF.congr (reflectedPair_real_germ hF hG hf hg hreal).symm

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
