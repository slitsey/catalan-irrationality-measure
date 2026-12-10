module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Implicit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial
attribute [local fun_prop] analyticAt_fst analyticAt_snd

noncomputable def quarticValue (c : Fin 5 → ℂ) (w : ℂ) : ℂ :=
  c 0 + c 1*w + c 2*w^2 + c 3*w^3 + c 4*w^4

theorem quarticValue_eval (p : ℂ[X]) (hp : p.natDegree < 5) (w : ℂ) :
    quarticValue (fun i : Fin 5 => p.coeff i) w = p.eval w := by
  have he := congrArg (fun q : ℂ[X] => q.eval w) (p.as_sum_range_C_mul_X_pow' hp)
  simpa [quarticValue, Finset.sum_range_succ] using he.symm

/-- A simple root of a continuously varying quartic has a locally continuous unique continuation. -/
theorem continuous_simple_quartic_root {T : Type*} [TopologicalSpace T]
    (F : T → ℂ[X]) (hcoeff : ∀ i < 5, Continuous (fun t => (F t).coeff i))
    (hdeg : ∀ t, (F t).natDegree = 4) {t₀ : T} {w₀ : ℂ}
    (hroot : (F t₀).eval w₀ = 0) (hsimple : (F t₀).derivative.eval w₀ ≠ 0) :
    ∃ f : T → ℂ, f t₀ = w₀ ∧
      (∀ᶠ t in 𝓝 t₀, ContinuousAt f t ∧ (F t).eval (f t) = 0) ∧
      ∀ᶠ p : T × ℂ in 𝓝 (t₀,w₀), (F p.1).eval p.2 = 0 ↔ f p.1 = p.2 := by
  let c : T → (Fin 5 → ℂ) := fun t i => (F t).coeff i
  have hc : Continuous c := continuous_pi fun i => hcoeff i (by omega)
  have hval : ∀ t w, quarticValue (c t) w = (F t).eval w :=
    fun t w => quarticValue_eval _ (by rw [hdeg]; norm_num) w
  have ha : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ℂ => quarticValue p.1 p.2) (c t₀,w₀) := by
    unfold quarticValue
    have hc (i : Fin 5) : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ℂ => p.1 i) (c t₀,w₀) :=
      ((ContinuousLinearMap.proj i : (Fin 5 → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
    exact (((hc 0).add ((hc 1).mul analyticAt_snd)).add ((hc 2).mul (analyticAt_snd.pow 2))).add
      (((hc 3).mul (analyticAt_snd.pow 3)).add ((hc 4).mul (analyticAt_snd.pow 4))) |>.congr (by filter_upwards [] with p; simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]; ring)
  have hd : deriv (fun w => quarticValue (c t₀) w) w₀ ≠ 0 := by
    have he : (fun w => quarticValue (c t₀) w) = fun w => (F t₀).eval w := funext (hval t₀)
    rw [he]
    simpa only [Polynomial.deriv] using hsimple
  obtain ⟨g,hg,hg0,hgr,hgu⟩ := Fields.Sheets.exists_analytic_root ha (by simpa only [hval] using hroot) hd
  let f : T → ℂ := fun t => g (c t)
  have hf0 : f t₀ = w₀ := hg0
  refine ⟨f,hf0,?_,?_⟩
  · filter_upwards [(hc.tendsto t₀).eventually hg.eventually_analyticAt,
      (hc.tendsto t₀).eventually hgr] with t hta htr
    exact ⟨hta.continuousAt.comp hc.continuousAt, by simpa only [hval] using htr⟩
  · have ht : Tendsto (fun p : T × ℂ => (c p.1,p.2)) (𝓝 (t₀,w₀)) (𝓝 (c t₀,w₀)) :=
      ((hc.comp continuous_fst).prodMk continuous_snd).tendsto _
    filter_upwards [ht.eventually hgu] with p hp
    simpa only [hval] using hp

end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity



