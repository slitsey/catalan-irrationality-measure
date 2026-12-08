module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.BoundaryRadicals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.LogExtension
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.PrimitiveExtension

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem real_mem_closure_upper (j : ℝ) : (j : ℂ) ∈ closure upper := by
  rw [Metric.mem_closure_iff]
  intro r hr
  refine ⟨(j : ℂ) + ((r/2 : ℝ) : ℂ)*I, ?_, ?_⟩
  · change 0 < ((j : ℂ) + ((r/2 : ℝ) : ℂ)*I).im
    simpa using half_pos hr
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (half_pos hr)]
    linarith

/-- An upper germ determines the value of its continuous continuation uniquely. -/
theorem boundary_value_eq {f g : ℂ → ℂ} {j : ℝ}
    (hf : ContinuousAt f (j : ℂ)) (hg : ContinuousAt g (j : ℂ))
    (he : f =ᶠ[𝓝[upper] (j : ℂ)] g) : f j = g j := by
  haveI : NeBot (𝓝[upper] (j : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upper j)
  exact tendsto_nhds_unique hf.continuousWithinAt (hg.continuousWithinAt.congr' he.symm)

theorem boundary_derivative {v θ W Θ : ℂ → ℂ} {j η : ℝ}
    (hv : AnalyticAt ℂ v (j : ℂ)) (hθ : AnalyticAt ℂ θ (j : ℂ)) (hj : j ≠ 0)
    (hev : v =ᶠ[𝓝[upper] (j : ℂ)] W) (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime η w) :
    deriv v (j : ℂ) = θ j*zPrime η j := by
  have he : deriv v =ᶠ[𝓝[upper] (j : ℂ)] (fun w => θ w*zPrime η w) := by
    filter_upwards [hev.derivWithin, heθ, self_mem_nhdsWithin] with w hw hθw hwu
    rw [derivWithin_of_isOpen upper_open hwu, derivWithin_of_isOpen upper_open hwu] at hw
    rw [hw,hder w hwu,← hθw]
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  apply boundary_value_eq hv.deriv.continuousAt _ he
  exact hθ.continuousAt.mul (continuousAt_const.mul
    (continuousAt_const.add ((continuousAt_id.inv₀ hn).pow 2)))

theorem projection_analytic_real (d : Data) {j : ℝ} (hj : j ≠ 0) :
    AnalyticAt ℂ d.z (j : ℂ) := by
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub (analyticAt_id.inv hn)))

theorem tipRoot_analytic_real (η : ℝ) {j : ℝ} (hj : j ≠ 0) :
    AnalyticAt ℂ (tipRoot η) (j : ℂ) := by
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  exact analyticAt_const.mul (analyticAt_id.add (analyticAt_id.inv hn))

theorem zPrime_analytic_real (η : ℝ) {j : ℝ} (hj : j ≠ 0) :
    AnalyticAt ℂ (zPrime η) (j : ℂ) := by
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  exact analyticAt_const.mul (analyticAt_const.add ((analyticAt_id.inv hn).pow 2))

theorem rootsExtension_square (d : Data) (J : ℝ) (z : ℂ) :
    d.rootsExtension J z ^ 2 = CoverAux.eval (branches d.roots) z := by
  rw [eval_branches]
  unfold Data.rootsExtension
  induction d.roots with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons, List.prod_cons, mul_pow, realRadicalExtension_sq, ih]

theorem piExtension_square (d : Data) (J : ℝ) (z : ℂ) :
    d.piExtension J z ^ 2 = CoverAux.eval d.E z := by
  simp only [Data.piExtension, Data.E, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    mul_pow, realRadicalExtension_sq]

theorem yExtension_square (d : Data) (h : d.Admissible) (J : ℝ) {w : ℂ} (hw : w ≠ 0) :
    d.yExtension J w ^ 2 = CoverAux.eval d.N (d.z w)^2 - d.piExtension J (d.z w)^2 := by
  have hc := congrArg (fun p => CoverAux.eval p (d.z w)) h.characteristic
  simp only [eval_sub, eval_pow, eval_mul, eval_C, ← piExtension_square d J] at hc
  have hQ : CoverAux.eval d.Q (d.z w) = tipRoot d.η w^2 := by
    simp only [Data.Q, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    rw [tipRoot_sq d.ξ d.η hw]
    simp only [Data.z, Complex.ofReal_pow]
  have hA : (Real.sqrt d.A : ℂ)^2 = (d.A : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.A_pos.le]
  rw [hQ] at hc
  calc
    d.yExtension J w^2 = (d.A : ℂ)*CoverAux.eval d.H (d.z w)^2 * tipRoot d.η w^2 * CoverAux.eval (branches d.roots) (d.z w) := by
      simp only [Data.yExtension, mul_pow, hA, rootsExtension_square]
    _ = _ := hc.symm

theorem phaseExpExtension_nonzero (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    d.phaseExpExtension (d.realProjection j) (j : ℂ) ≠ 0 := by
  have hpi := d.piExtension_ne_zero (d.realProjection j) hp h1 he
  have hpic : d.piExtension (d.realProjection j) (d.z (j : ℂ)) ≠ 0 := by simpa only [Data.z_ofReal] using hpi
  have hy := yExtension_square d h (d.realProjection j) (w := (j : ℂ)) (by exact_mod_cast hj)
  intro hz
  have hn := (div_eq_zero_iff.mp hz).resolve_right hpic
  have heq : CoverAux.eval d.N (d.z (j : ℂ)) = -d.yExtension (d.realProjection j) (j : ℂ) := eq_neg_of_add_eq_zero_left hn
  rw [heq, neg_sq] at hy
  have hzero : d.piExtension (d.realProjection j) (d.z (j : ℂ))^2 = 0 := by linear_combination hy
  exact (pow_ne_zero 2 hpic) hzero

theorem phaseExpExtension_analytic_real (d : Data) {j : ℝ} (hj : j ≠ 0)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    AnalyticAt ℂ (d.phaseExpExtension (d.realProjection j)) (j : ℂ) := by
  have hz := projection_analytic_real d hj
  have hN := (Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))
  have hH := (Polynomial.differentiable (d.H.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))
  have hπ : AnalyticAt ℂ (d.piExtension (d.realProjection j)) (d.z (j : ℂ)) := by
    simpa only [Data.z_ofReal] using d.piExtension_analyticAt (d.realProjection j) h1 he
  have hroots : AnalyticAt ℂ (d.rootsExtension (d.realProjection j)) (d.z (j : ℂ)) := by
    simpa only [Data.z_ofReal] using d.rootsExtension_analyticAt (d.realProjection j) hr
  have hden : d.piExtension (d.realProjection j) (d.z (j : ℂ)) ≠ 0 := by
    simpa only [Data.z_ofReal] using d.piExtension_ne_zero (d.realProjection j) hp h1 he
  exact ((hN.comp hz).add (((analyticAt_const.mul (hH.comp hz)).mul (tipRoot_analytic_real d.η hj)).mul
    (hroots.comp hz))).div (hπ.comp hz) hden

/-- Both marked functions continue analytically across every ordinary finite
boundary point. Charges and real branch endpoints are the only exclusions. -/
theorem regular_boundary_extension (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    ∃ θ v : ℂ → ℂ, AnalyticAt ℂ θ (j : ℂ) ∧ AnalyticAt ℂ v (j : ℂ) ∧
      θ =ᶠ[𝓝[upper] (j : ℂ)] Θ ∧ v =ᶠ[𝓝[upper] (j : ℂ)] W := by
  obtain ⟨θ, hθ, heθ⟩ := extend_log_across_real j hΘ
    (phaseExpExtension_analytic_real d hj hp h1 he hr) (phaseExpExtension_nonzero d h hj hp h1 he) (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hexp w hw).trans (d.phaseExpExtension_eq h.η_pos (d.realProjection j) hw).symm)
  obtain ⟨v, hv, hev⟩ := extend_primitive_across_real j hW (hθ.mul (zPrime_analytic_real d.η hj)) (by
    filter_upwards [heθ, self_mem_nhdsWithin] with w hw hwu
    rw [hder w hwu]
    change Θ w*zPrime d.η w = θ w*zPrime d.η w
    rw [hw])
  exact ⟨θ,v,hθ,hv,heθ,hev⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
