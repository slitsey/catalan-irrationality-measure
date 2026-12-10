module

public import CatalanCore.Uniform.Decay.Machine.Cluster
public import CatalanCore.Uniform.Decay.Machine.Eval.FastLift
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartCore
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartCauchy
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartRoot

@[expose] public section

/-!# DF05 pw-assemble: the analytic chart branch and its Taylor coefficients

* `cpolyAt_expand`: `cpolyAt c x z = Σ_k cpolyAt (zCoeff c k) x 0 · z^k` (the polynomial in the base variable).
* `chart_analytic`: the unique root `w(τ)` in a compact `W` of a Krawczyk-certified `Q` over the closed disc
  `|τ| ≤ R` is continuous there and complex differentiable inside (local analytic branch + uniqueness).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial)
open Filter Topology

theorem eval_expand {n : ℕ} (z : ℂ) (x : Fin n → ℝ) (D : ℕ) :
    ∀ p : CandidatePolynomial (CandidateKept n), (∀ t ∈ p, t.powers none ≤ D) →
    CandidatePolynomial.eval (Rat.castHom ℂ) (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) p =
      ∑ k ∈ Finset.range (D + 1), z ^ k * CandidatePolynomial.eval (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim (0 : ℂ) (fun j => (x j : ℂ)))
        ((p.filter fun t => decide (t.powers none = k)).map fun t =>
          (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n))) := by
  intro p
  induction p with
  | nil => intro _; simp [CandidatePolynomial.eval]
  | cons t p ih =>
    intro hp
    have ih' := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    have ht : t.powers none ≤ D := hp t (List.mem_cons_self ..)
    set m0 : ℂ := CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim (0 : ℂ) (fun j => (x j : ℂ)))
      (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n)) with hm0
    have hm : CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) t = z ^ t.powers none * m0 := by
      simp only [hm0, CandidatePolynomial.evalMonomial, Fintype.prod_option, Option.elim_none, Option.elim_some]
      simp only [if_true, pow_zero, one_mul, reduceCtorEq, if_false]
      ring
    have hk : ∀ k : ℕ, z ^ k * CandidatePolynomial.eval (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim (0 : ℂ) (fun j => (x j : ℂ)))
        (((t :: p).filter fun t => decide (t.powers none = k)).map fun t =>
          (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n))) =
        z ^ k * CandidatePolynomial.eval (Rat.castHom ℂ)
          (fun i : CandidateKept n => i.elim (0 : ℂ) (fun j => (x j : ℂ)))
          ((p.filter fun t => decide (t.powers none = k)).map fun t =>
            (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n))) +
        if k = t.powers none then z ^ t.powers none * m0 else 0 := by
      intro k
      by_cases h : t.powers none = k
      · subst h
        simp only [List.filter_cons, decide_true, if_true, List.map_cons, CandidatePolynomial.eval,
          List.sum_cons, ← hm0]
        ring
      · have h' : ¬ (k = t.powers none) := fun e => h e.symm
        simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, if_false, h', add_zero]
    rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib, ← ih', Finset.sum_ite_eq' ]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))]
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons, hm]
    ring

theorem zdeg_foldl_max_ge {n : ℕ} (l : List (CandidateMonomial (CandidateKept n))) (acc : ℕ) :
    acc ≤ l.foldl (fun m t => max m (t.powers none)) acc ∧
      ∀ t ∈ l, t.powers none ≤ l.foldl (fun m t => max m (t.powers none)) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons u l ih =>
    obtain ⟨h1, h2⟩ := ih (max acc (u.powers none))
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_trans (le_max_right _ _) h1
    · exact h2 t ht

theorem cpolyAt_expand {n : ℕ} (c : CFP n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt c x z = ∑ k ∈ Finset.range (c.zdeg + 1), cpolyAt (c.zCoeff k) x 0 * z ^ k := by
  have hr := eval_expand z x c.zdeg c.realCoefficients (fun t ht => by
    unfold CFP.zdeg
    exact (zdeg_foldl_max_ge _ 0).2 t (List.mem_append_left _ ht))
  have hi := eval_expand z x c.zdeg c.imagCoefficients (fun t ht => by
    unfold CFP.zdeg
    exact (zdeg_foldl_max_ge _ 0).2 t (List.mem_append_right _ ht))
  unfold cpolyAt CFP.zCoeff
  simp only [hr, hi, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring


/-- The chart branch: the unique root in a compact `W` of a certified family over the closed disc `|τ| ≤ R` is
continuous there and complex differentiable inside (local analytic branch + uniqueness). -/
theorem chart_analytic {n : ℕ} (Q : CurvePoly n) (x : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {W : Set ℂ}
    (hW : IsCompact W) (hT : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∃! w, w ∈ W ∧ Q.eval x τ w = 0)
    (hsimple : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ w ∈ W, Q.eval x τ w = 0 →
      (Q.pder .y).eval x τ w ≠ 0) :
    ∃ w : ℂ → ℂ, (∀ τ ∈ Metric.closedBall (0 : ℂ) R, w τ ∈ W ∧ Q.eval x τ (w τ) = 0) ∧
      (∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ W, Q.eval x τ v = 0 → v = w τ) ∧
      ContinuousOn w (Metric.closedBall (0 : ℂ) R) ∧ DifferentiableOn ℂ w (Metric.ball (0 : ℂ) R) := by
  classical
  let w : ℂ → ℂ := fun τ => if h : ∃ v, v ∈ W ∧ Q.eval x τ v = 0 then Classical.choose h else 0
  have hw : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, w τ ∈ W ∧ Q.eval x τ (w τ) = 0 := by
    intro τ hτ
    obtain ⟨v, hv, _⟩ := hT τ hτ
    have h : ∃ v, v ∈ W ∧ Q.eval x τ v = 0 := ⟨v, hv⟩
    simp only [w, dif_pos h]
    exact Classical.choose_spec h
  have huniq : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ W, Q.eval x τ v = 0 → v = w τ := by
    intro τ hτ v hv hq
    obtain ⟨v₀, _, hu⟩ := hT τ hτ
    exact (hu v ⟨hv, hq⟩).trans (hu (w τ) (hw τ hτ)).symm
  have hwc : ContinuousOn w (Metric.closedBall (0 : ℂ) R) :=
    continuousOn_of_unique_root hW (G := fun τ v => Q.eval x τ v) (Q.continuous_eval x) hw huniq
  refine ⟨w, hw, huniq, hwc, ?_⟩
  intro τ0 hτ0
  have hτ0c : τ0 ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hτ0
  obtain ⟨Y, hYd, -, -, hYev⟩ := Q.exists_localBranch x (z0 := τ0) (y0 := w τ0) (hw τ0 hτ0c).2
    (hsimple τ0 hτ0c _ (hw τ0 hτ0c).1 (hw τ0 hτ0c).2)
  have hnhds : Metric.closedBall (0 : ℂ) R ∈ 𝓝 τ0 :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hτ0) Metric.ball_subset_closedBall
  have hcont : ContinuousAt w τ0 := hwc.continuousAt hnhds
  have hpair : Tendsto (fun τ => (τ, w τ)) (𝓝 τ0) (𝓝 (τ0, w τ0)) :=
    continuousAt_id.prodMk hcont
  have hev := hpair.eventually hYev
  have heq : w =ᶠ[𝓝 τ0] Y := by
    filter_upwards [hev, hnhds] with τ h1 h2
    exact h1 (hw τ h2).2
  exact (hYd.congr_of_eventuallyEq heq).differentiableWithinAt


theorem toPolynomial_eval {n : ℕ} (c : CFP n) (x : Fin n → ℝ) (z : ℂ) :
    (c.toPolynomial x).eval z = cpolyAt c x z := by
  rw [cpolyAt_expand]
  unfold CFP.toPolynomial
  simp only [CFP.zdeg, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

theorem toPolynomial_coeff_all {n : ℕ} (c : CFP n) (x : Fin n → ℝ) (j : ℕ) :
    (c.toPolynomial x).coeff j = cpolyAt (c.zCoeff j) x 0 := by
  by_cases hj : j < c.zdeg + 1
  · exact toPolynomial_coeff c x j hj
  · have h1 : (c.toPolynomial x).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (toPolynomial_natDegree_le c x) (by omega))
    have hempty : ∀ p : CandidatePolynomial (CandidateKept n), (∀ t ∈ p, t.powers none < j) →
        ((p.filter fun t => decide (t.powers none = j)).map fun t =>
          (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n))) = [] := by
      intro p hp
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro t ht; have := hp t ht; simp; omega
    have hb : ∀ t ∈ c.realCoefficients ++ c.imagCoefficients, t.powers none < j := fun t ht =>
      lt_of_le_of_lt ((zdeg_foldl_max_ge _ 0).2 t ht) (by unfold CFP.zdeg at hj; omega)
    rw [h1]
    unfold cpolyAt CFP.zCoeff
    dsimp only
    rw [hempty _ (fun t ht => hb t (List.mem_append_left _ ht)),
      hempty _ (fun t ht => hb t (List.mem_append_right _ ht))]
    simp [CandidatePolynomial.eval]


/-- The analytic chart branch has Taylor coefficients `b` at `0` (Cauchy estimate on `|τ| = R`) which form a
formal power-series root of the blown-up polynomial. -/
theorem chart_taylor_root {n : ℕ} (Q : CurvePoly n) (x : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {W : Set ℂ}
    (hW : IsCompact W) {Mw : ℝ} (hMw : ∀ v ∈ W, ‖v‖ ≤ Mw)
    (hT : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∃! w, w ∈ W ∧ Q.eval x τ w = 0)
    (hsimple : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ w ∈ W, Q.eval x τ w = 0 →
      (Q.pder .y).eval x τ w ≠ 0) :
    ∃ (w : ℂ → ℂ) (b : ℕ → ℂ),
      (∀ τ ∈ Metric.closedBall (0 : ℂ) R, w τ ∈ W ∧ Q.eval x τ (w τ) = 0) ∧
      (∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ W, Q.eval x τ v = 0 → v = w τ) ∧
      ContinuousOn w (Metric.closedBall (0 : ℂ) R) ∧ DifferentiableOn ℂ w (Metric.ball (0 : ℂ) R) ∧
      Eval.IsTaylor w b ∧ (∀ j, ‖b j‖ ≤ Mw * (R ^ j)⁻¹) ∧
      (∀ τ : ℂ, ‖τ‖ ≤ R / 2 → ∀ K : ℕ, ‖w τ - ∑ i ∈ Finset.range K, b i * τ ^ i‖ ≤ 2 * Mw * (‖τ‖ / R) ^ K) ∧
      Eval.evalSeries (fun k => ((CFP.toPolynomial (Q.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ)) Q.deg
        (PowerSeries.mk b) = 0 := by
  obtain ⟨w, hw, huniq, hwc, hwd⟩ := chart_analytic Q x hR hW hT hsimple
  have hcirc : ∀ τ : ℂ, ‖τ‖ = R → ‖w τ‖ ≤ Mw := fun τ hτ =>
    hMw _ (hw τ (by simp [hτ])).1
  have hM0 : 0 ≤ Mw := le_trans (norm_nonneg _) (hcirc (R : ℂ) (by simp [abs_of_pos hR]))
  obtain ⟨b, hb, hbd, hrem⟩ := Eval.cauchy_taylor hR hM0 hwc hwd hcirc
  refine ⟨w, b, hw, huniq, hwc, hwd, hb, hbd, hrem, ?_⟩
  set P : ℕ → Polynomial ℂ := fun k => CFP.toPolynomial (Q.coeffAt k) x with hP
  have hbs : Eval.IsTaylor w fun j => PowerSeries.coeff j (PowerSeries.mk b) := by
    simpa [PowerSeries.coeff_mk] using hb
  have hF : Eval.IsTaylor (fun τ => ∑ k ∈ Finset.range (Q.deg + 1), (P k).eval τ * w τ ^ k)
      (fun j => PowerSeries.coeff j (Eval.evalSeries (fun k => ((P k : Polynomial ℂ) : PowerSeries ℂ)) Q.deg
        (PowerSeries.mk b))) := by
    have := Eval.IsTaylor.sum (Finset.range (Q.deg + 1))
      (f := fun k τ => (P k).eval τ * w τ ^ k)
      (c := fun k j => PowerSeries.coeff j (((P k : Polynomial ℂ) : PowerSeries ℂ) * (PowerSeries.mk b) ^ k))
      (fun k _ => (Eval.isTaylor_polySeries (P k)).mul (hbs.pow k))
    have hc : (fun j => ∑ k ∈ Finset.range (Q.deg + 1),
        PowerSeries.coeff j (((P k : Polynomial ℂ) : PowerSeries ℂ) * (PowerSeries.mk b) ^ k)) =
        fun j => PowerSeries.coeff j (Eval.evalSeries (fun k => ((P k : Polynomial ℂ) : PowerSeries ℂ)) Q.deg
          (PowerSeries.mk b)) := by
      funext j
      simp only [Eval.evalSeries, map_sum]
    rw [hc] at this
    exact this
  have hz : ∀ᶠ τ in nhds (0 : ℂ), ∑ k ∈ Finset.range (Q.deg + 1), (P k).eval τ * w τ ^ k = 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hR] with τ hτ
    have h1 := Q.eval_eq_range x τ (w τ)
    rw [(hw τ hτ).2] at h1
    have hcv : ∀ k ∈ Finset.range (Q.deg + 1), (P k).eval τ = Q.cval x τ k := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [hP, toPolynomial_eval, CurvePoly.cval, CurvePoly.coeffAt, dif_pos hk']
    rw [Finset.sum_congr rfl (fun k hk => by rw [hcv k hk])]
    exact h1.symm
  have hF0 := hF.congr hz
  have hzero : Eval.IsTaylor (fun _ : ℂ => (0 : ℂ)) (fun _ => 0) := by
    simpa using Eval.isTaylor_poly 0
  have := Eval.IsTaylor.unique hF0 hzero
  ext j
  have := congrFun this j
  simpa using this


theorem IsTaylor.zero_coeff {f : ℂ → ℂ} {c : ℕ → ℂ} (h : Eval.IsTaylor f c) (hc : ContinuousAt f 0) :
    c 0 = f 0 := by
  have h1 := h 1
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h1
  have h2 : Tendsto (fun τ : ℂ => f τ - c 0) (𝓝 0) (𝓝 0) := by
    refine h1.trans_tendsto ?_
    have : Tendsto (fun τ : ℂ => ‖τ‖ ^ 1) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ 1)) :=
      ((continuous_norm.pow 1).tendsto 0)
    simpa using this
  have h3 : Tendsto (fun τ : ℂ => f τ - c 0) (𝓝 0) (𝓝 (f 0 - c 0)) := hc.tendsto.sub_const _
  have := tendsto_nhds_unique h2 h3
  exact (sub_eq_zero.mp this.symm).symm

theorem derivConst_eq {n : ℕ} (Q : CurvePoly n) (x : Fin n → ℝ) (c : ℂ) :
    Eval.derivConst (fun k => ((CFP.toPolynomial (Q.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ)) Q.deg c =
      (Q.pder .y).eval x 0 c := by
  have h1 := Q.hasDerivAt_eval_y x 0 c
  have h2 : HasDerivAt (fun v : ℂ => ∑ k ∈ Finset.range (Q.deg + 1), Q.cval x 0 k * v ^ k)
      (∑ k ∈ Finset.range (Q.deg + 1), Q.cval x 0 k * ((k : ℂ) * c ^ (k - 1))) c := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    simpa using (hasDerivAt_pow k c).const_mul (Q.cval x 0 k)
  have hfun : (fun v : ℂ => Q.eval x 0 v) = fun v => ∑ k ∈ Finset.range (Q.deg + 1), Q.cval x 0 k * v ^ k :=
    funext fun v => Q.eval_eq_range x 0 v
  rw [hfun] at h1
  rw [h1.unique h2]
  unfold Eval.derivConst
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have : PowerSeries.constantCoeff ((CFP.toPolynomial (Q.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ) =
      Q.cval x 0 k := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, toPolynomial_eval]
    simp [CurvePoly.cval, CurvePoly.coeffAt, hk']
  rw [this]; ring

/-- The coefficient series (in the base variable) of the coefficients of `Q`, on balls. -/
def coefSeries {n : ℕ} (S : ℕ) (Q : CurvePoly n) (xs : Fin n → Eval.FBall) (K : ℕ) : ℕ → Eval.BSeries :=
  fun k => ⟨(List.range K).map fun j => (CFP.zCoeff (Q.coeffAt k) j).evalBall S xs Eval.FBall.zero⟩

theorem coefSeries_sound {n S : ℕ} (hS : 0 < S) (Q : CurvePoly n) {xs : Fin n → Eval.FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) (K k : ℕ) :
    (coefSeries S Q xs K k).Contains S fun j =>
      PowerSeries.coeff j ((CFP.toPolynomial (Q.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ) := by
  intro j hj
  have hj' : j < K := by simpa [coefSeries, Eval.BSeries.len] using hj
  simp only [Polynomial.coeff_coe, toPolynomial_coeff_all]
  have : (coefSeries S Q xs K k).get j = (CFP.zCoeff (Q.coeffAt k) j).evalBall S xs Eval.FBall.zero := by
    simp [coefSeries, Eval.BSeries.get, List.getD_eq_getElem?_getD, hj']
  rw [this]
  have := cpolyEvalBall_sound hS (CFP.zCoeff (Q.coeffAt k) j) hxs (Eval.FBall.zero_sound S) (x := x)
  rwa [zCoeff_z_indep] at this


/-- The ball enclosure of the Taylor coefficients of the chart branch (`rootStep`). -/
theorem chart_root_balls {n S : ℕ} (hS : 0 < S) (Q : CurvePoly n) {xs : Fin n → Eval.FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {R : ℝ} (hR : 0 < R) {W : Set ℂ}
    (hW : IsCompact W) {Mw : ℝ} (hMw : ∀ v ∈ W, ‖v‖ ≤ Mw)
    (hT : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∃! w, w ∈ W ∧ Q.eval x τ w = 0)
    (hsimple : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ w ∈ W, Q.eval x τ w = 0 →
      (Q.pder .y).eval x τ w ≠ 0) (K : ℕ) {W0 idB : Eval.FBall}
    (hW0 : ∀ v ∈ W, W0.Contains S v) (hid : ∀ v ∈ W, idB.Contains S ((Q.pder .y).eval x 0 v)⁻¹) :
    ∃ (w : ℂ → ℂ) (b : ℕ → ℂ),
      (∀ τ ∈ Metric.closedBall (0 : ℂ) R, w τ ∈ W ∧ Q.eval x τ (w τ) = 0) ∧
      (∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ W, Q.eval x τ v = 0 → v = w τ) ∧
      ContinuousOn w (Metric.closedBall (0 : ℂ) R) ∧ DifferentiableOn ℂ w (Metric.ball (0 : ℂ) R) ∧
      Eval.IsTaylor w b ∧ (∀ j, ‖b j‖ ≤ Mw * (R ^ j)⁻¹) ∧
      (∀ τ : ℂ, ‖τ‖ ≤ R / 2 → ∀ K : ℕ, ‖w τ - ∑ i ∈ Finset.range K, b i * τ ^ i‖ ≤ 2 * Mw * (‖τ‖ / R) ^ K) ∧
      (∀ j, j < K → ((Eval.BSeries.rootStep S (coefSeries S Q xs K) Q.deg K W0 idB K).getD j
        Eval.FBall.zero).Contains S (b j)) := by
  obtain ⟨w, b, hw, huniq, hwc, hwd, hb, hbd, hrem, hroot⟩ :=
    chart_taylor_root Q x hR hW hMw hT hsimple
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by simp [hR.le]
  have hcont0 : ContinuousAt w 0 := hwc.continuousAt (Metric.closedBall_mem_nhds _ hR)
  have hb0 : b 0 = w 0 := IsTaylor.zero_coeff hb hcont0
  refine ⟨w, b, hw, huniq, hwc, hwd, hb, hbd, hrem, ?_⟩
  have hsound := Eval.BSeries.rootStep_sound hS
    (fun k => ((CFP.toPolynomial (Q.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ))
    (coefSeries S Q xs K) Q.deg K (w := PowerSeries.mk b) hroot
    (fun k => coefSeries_sound hS Q hxs K k)
    (fun k => by simp [coefSeries, Eval.BSeries.len])
    (W0 := W0) (idB := idB)
    (by rw [PowerSeries.coeff_mk, hb0]; exact hW0 _ (hw 0 h0).1)
    (by
      rw [PowerSeries.coeff_mk, hb0, derivConst_eq]
      exact hid _ (hw 0 h0).1)
    (by
      rw [PowerSeries.coeff_mk, hb0, derivConst_eq]
      exact hsimple 0 h0 _ (hw 0 h0).1 (hw 0 h0).2)
  intro j hj
  have := hsound K le_rfl j hj
  simpa [PowerSeries.coeff_mk] using this

end CatalanCore.Uniform.Decay.Machine
