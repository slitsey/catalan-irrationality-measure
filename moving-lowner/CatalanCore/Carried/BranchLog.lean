/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Carried holomorphic logarithm branch and uniqueness

Source: TauCeti/Analysis/Complex/BranchLogRoot.lean, through
ContinuousOn.eqOn_of_eqOn_exp_comp. 
Copyright and theorem proofs are retained. Imports are Mathlib only; the TauCeti
package itself is neither imported nor built.
-/
@[expose] public section

namespace TauCeti

open Complex Set

/-- The branch of the logarithm **based at `a`**: the translate of Mathlib's principal branch that
takes the value `a` at the point `Complex.exp a`, its branch cut rotated away from there. -/
private noncomputable def logBranch (a v : ℂ) : ℂ := a + Complex.log (v / Complex.exp a)

/-- The branch based at `a` is complex differentiable wherever the translated point misses the
branch cut. -/
private theorem differentiableAt_logBranch {a v : ℂ} (h : v / Complex.exp a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (logBranch a) v :=
  ((differentiableAt_id.div_const _).clog h).const_add _

/-- **The branch based at `a` inverts `Complex.exp`** on the strip of height `2 π` centred at `a`,
because `Complex.log_exp` inverts it on `-π < im ≤ π`. -/
private theorem logBranch_exp {a w : ℂ} (h₁ : -Real.pi < (w - a).im) (h₂ : (w - a).im ≤ Real.pi) :
    logBranch a (Complex.exp w) = w := by
  rw [logBranch, ← Complex.exp_sub, Complex.log_exp h₁ h₂]
  ring

/-- Near any point of an open set, a continuous branch `L` of `log ∘ g` coincides with the
branch of the logarithm based at `L z₀`, composed with `g`: continuity confines `L z - L z₀` to
the strip on which that branch inverts `Complex.exp`. -/
private theorem eventuallyEq_logBranch_comp {U : Set ℂ} (hU : IsOpen U) {L g : ℂ → ℂ}
    (hL : ContinuousOn L U) (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    L =ᶠ[nhds z₀] logBranch (L z₀) ∘ g := by
  set w₀ : ℂ := L z₀ with hw₀
  -- `L` is continuous at `z₀` in the ambient sense, `U` being open.
  have hLat : ContinuousAt L z₀ := (hL.continuousAt (hU.mem_nhds hz₀))
  -- Continuity confines `L z - w₀` to the strip where the branch based at `w₀` inverts `exp`.
  have hstrip : ∀ᶠ z in nhds z₀, |(L z - w₀).im| < Real.pi := by
    have hcont : ContinuousAt (fun z => |(L z - w₀).im|) z₀ := by
      exact (continuous_abs.comp Complex.continuous_im).continuousAt.comp
        (hLat.sub continuousAt_const)
    have hz : |(L z₀ - w₀).im| < Real.pi := by
      simp [hw₀, Real.pi_pos]
    exact hcont (Iio_mem_nhds hz)
  filter_upwards [hstrip, hU.mem_nhds hz₀] with z hz hzU
  have hgz : g z = Complex.exp (L z) := (hEq hzU).symm
  simp only [Function.comp_apply, hgz]
  exact (logBranch_exp (by linarith [abs_lt.mp hz |>.1]) (le_of_lt (abs_lt.mp hz).2)).symm

/-- The value of `g` at `z₀`, translated by the branch based at `L z₀`, is `1`, which lies in the
slit plane. -/
private theorem div_exp_mem_slitPlane {U : Set ℂ} {L g : ℂ → ℂ}
    (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    g z₀ / Complex.exp (L z₀) ∈ Complex.slitPlane := by
  rw [← hEq hz₀, Function.comp_apply, div_self (Complex.exp_ne_zero _)]
  exact Complex.one_mem_slitPlane

/-- **The local upgrade.** A continuous branch `L` of `log ∘ g` on an open set is complex
differentiable wherever `g` is, because near any point it coincides with an honest local branch of
`log` composed with `g`. -/
private theorem differentiableAt_of_continuousOn_exp_comp {U : Set ℂ} (hU : IsOpen U)
    {L g : ℂ → ℂ} (hL : ContinuousOn L U) (hEq : EqOn (Complex.exp ∘ L) g U)
    (hg : DifferentiableOn ℂ g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    DifferentiableAt ℂ L z₀ :=
  ((differentiableAt_logBranch (div_exp_mem_slitPlane hEq hz₀)).comp z₀
    ((hg z₀ hz₀).differentiableAt (hU.mem_nhds hz₀))).congr_of_eventuallyEq
    (eventuallyEq_logBranch_comp hU hL hEq hz₀)

/-- **A holomorphic branch of `log ∘ g` on a simply connected domain.** If `g` is holomorphic and
nowhere zero on a simply connected open `U ⊆ ℂ`, there is a holomorphic `f` on `U` with
`exp ∘ f = g`. Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` supplies the branch; only its
holomorphy is added here. -/
theorem exists_differentiableOn_eqOn_exp_comp {U : Set ℂ} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hU₀ : 0 ∉ g '' U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ EqOn (Complex.exp ∘ f) g U := by
  obtain ⟨L, hLc, hLeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hU₀
  refine ⟨L, fun z hz => ?_, hLeq⟩
  exact ((differentiableAt_of_continuousOn_exp_comp hUo hLc hLeq hg hz).differentiableWithinAt)

/-- **A real-smooth branch of `log ∘ g` on a simply connected domain.** If `g` is real `Cⁿ` and
nowhere zero on a simply connected open `U ⊆ ℂ`, there is a real `Cⁿ` function `f` on `U` with
`exp ∘ f = g`. Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` supplies the branch; only its
smoothness is added here. -/
theorem exists_contDiffOn_eqOn_exp_comp {U : Set ℂ} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {n : WithTop ℕ∞} {g : ℂ → ℂ} (hg : ContDiffOn ℝ n g U)
    (hU₀ : 0 ∉ g '' U) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ n f U ∧ EqOn (Complex.exp ∘ f) g U := by
  obtain ⟨L, hLc, hLeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hU₀
  refine ⟨L, fun z hz => ?_, hLeq⟩
  have hbranch : ContDiffAt ℂ n (logBranch (L z)) (g z) :=
    contDiffAt_const.add ((Complex.contDiffAt_log (div_exp_mem_slitPlane hLeq hz)).comp (g z)
      (contDiffAt_id.div_const _))
  exact (((hbranch.restrict_scalars ℝ).comp z ((hg z hz).contDiffAt (hUo.mem_nhds hz)))
    |>.congr_of_eventuallyEq (eventuallyEq_logBranch_comp hUo hLc hLeq hz)).contDiffWithinAt

/-- **A smooth phase of a smooth unimodular map on the plane.** A real `Cⁿ` map `h : ℂ → ℂ` with
`‖h z‖ = 1` everywhere is `exp (f z * I)` for a real `Cⁿ` function `f : ℂ → ℝ`. -/
theorem exists_contDiff_eq_exp_ofReal_mul_I {n : WithTop ℕ∞} {h : ℂ → ℂ} (hh : ContDiff ℝ n h)
    (hnorm : ∀ z, ‖h z‖ = 1) :
    ∃ f : ℂ → ℝ, ContDiff ℝ n f ∧ ∀ z, h z = Complex.exp (f z * Complex.I) := by
  have hU : IsSimplyConnected (univ : Set ℂ) :=
    have : ContractibleSpace (univ : Set ℂ) := Convex.contractibleSpace convex_univ univ_nonempty
    SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, hLh⟩ := exists_contDiffOn_eqOn_exp_comp hU isOpen_univ hh.contDiffOn
    (by rintro ⟨z, -, hz⟩; simpa [hz] using hnorm z)
  -- `L` is purely imaginary, since `|exp (L z)| = exp (re (L z)) = 1`.
  refine ⟨fun z => (L z).im, Complex.imCLM.contDiff.comp (contDiffOn_univ.1 hL), fun z => ?_⟩
  have hLz : Complex.exp (L z) = h z := hLh (mem_univ z)
  have hre : (L z).re = 0 := by simpa [← hLz, Complex.norm_exp] using hnorm z
  rw [← hLz]
  congr 1
  apply Complex.ext <;> simp [hre]

/-- **A holomorphic `n`-th root on a simply connected domain.** The Koebe square-root step of the
Riemann mapping theorem is the case `n = 2`. -/
theorem exists_differentiableOn_pow_eq {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hU₀ : 0 ∉ g '' U) {n : ℕ} (hn : n ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ EqOn (fun z => f z ^ n) g U := by
  obtain ⟨L, hLd, hLeq⟩ := exists_differentiableOn_eqOn_exp_comp hUc hUo hg hU₀
  refine ⟨fun z => Complex.exp (L z / n), fun z hz => ((hLd z hz).div_const _).cexp,
    fun z hz => ?_⟩
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmul : (n : ℂ) * (L z / n) = L z := by field_simp
  have hpow : Complex.exp (L z / n) ^ n = Complex.exp (L z) := by
    rw [← Complex.exp_natCast_mul, hmul]
  simpa only [hpow, Function.comp_apply] using hLeq hz

/-- The germ form of `TauCeti.exists_differentiableOn_pow_eq`: a holomorphic germ that does not
vanish at `z₀` has a holomorphic `n`-th root near `z₀`. -/
private lemma exists_eventuallyEq_pow_of_ne_zero {A : ℂ → ℂ} {z₀ : ℂ} {n : ℕ}
    (hA : AnalyticAt ℂ A z₀) (h0 : A z₀ ≠ 0) (hn : n ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ ∀ᶠ z in nhds z₀, h z ^ n = A z := by
  -- A small enough disc about `z₀` is holomorphic and zero-free, and simply connected because
  -- it is contractible, so the branch above applies on it.
  have hloc : ∀ᶠ z in nhds z₀, AnalyticAt ℂ A z ∧ A z ≠ 0 :=
    hA.eventually_analyticAt.and (hA.continuousAt.eventually_ne h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hsc : IsSimplyConnected (Metric.ball z₀ r) := by
    have : ContractibleSpace (Metric.ball z₀ r) := Metric.contractibleSpace_ball hr
    exact SimplyConnectedSpace.ofContractible _
  have hAd : DifferentiableOn ℂ A (Metric.ball z₀ r) := fun z hz =>
    ((hball (Metric.mem_ball.mp hz)).1.differentiableAt).differentiableWithinAt
  have hA0 : (0 : ℂ) ∉ A '' Metric.ball z₀ r := by
    rintro ⟨z, hz, hz0⟩
    exact (hball (Metric.mem_ball.mp hz)).2 hz0
  obtain ⟨h, hhd, hheq⟩ := exists_differentiableOn_pow_eq hsc Metric.isOpen_ball hAd hA0 hn
  have hnhds : Metric.ball z₀ r ∈ nhds z₀ := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  exact ⟨h, DifferentiableOn.analyticAt hhd hnhds,
    by filter_upwards [hnhds] with z hz using hheq hz⟩

/-- **When a holomorphic germ has a holomorphic `n`-th root**: exactly when `n` divides its order
of vanishing. This weakens the zero-free hypothesis of `TauCeti.exists_differentiableOn_pow_eq`,
which is the case of order `0`, to the divisibility condition, and records that the condition is
sharp. A germ of order `⊤`, one vanishing identically near `z₀`, is included: `n ≠ 0` divides
`⊤`. -/
theorem exists_eventuallyEq_pow_iff_dvd {A : ℂ → ℂ} {z₀ : ℂ} {n : ℕ} (hA : AnalyticAt ℂ A z₀)
    (hn : n ≠ 0) :
    (∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z₀ ∧ ∀ᶠ z in nhds z₀, A z = ψ z ^ n) ↔
      (n : ℕ∞) ∣ analyticOrderAt A z₀ := by
  constructor
  · rintro ⟨ψ, hψ, hψeq⟩
    have hpi : A =ᶠ[nhds z₀] ψ ^ n := by
      filter_upwards [hψeq] with z hz
      simpa using hz
    exact ⟨analyticOrderAt ψ z₀, by
      rw [analyticOrderAt_congr hpi, analyticOrderAt_pow hψ, nsmul_eq_mul]⟩
  · intro hdvd
    rcases eq_or_ne (analyticOrderAt A z₀) ⊤ with htop | htop
    · -- Order `⊤`: the germ vanishes near `z₀`, and the zero germ is its own `n`-th root.
      refine ⟨0, analyticAt_const, ?_⟩
      filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz
      simp [hz, zero_pow hn]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨k, hk⟩ : n ∣ m := by
        obtain ⟨c, hc⟩ := hdvd
        rcases eq_or_ne c ⊤ with rfl | hc'
        · rw [← hm, ENat.mul_top (by exact_mod_cast hn)] at hc
          exact absurd hc.symm (by simp)
        · obtain ⟨j, rfl⟩ := ENat.ne_top_iff_exists.mp hc'
          exact ⟨j, by exact_mod_cast hm.trans hc⟩
      -- Factor out the zero: `A z = (z - z₀) ^ (n * k) • g z` near `z₀`, with `g z₀ ≠ 0`.
      obtain ⟨g, hg, hg0, hgeq⟩ :=
        hA.analyticOrderAt_eq_natCast.mp (by rw [← hm, hk])
      obtain ⟨h, hh, hheq⟩ := exists_eventuallyEq_pow_of_ne_zero hg hg0 hn
      refine ⟨fun z => (z - z₀) ^ k * h z, ((analyticAt_id.sub analyticAt_const).pow k).mul hh, ?_⟩
      filter_upwards [hgeq, hheq] with z hz hz'
      rw [hz, smul_eq_mul, ← hz', mul_pow, ← pow_mul, mul_comm k n]

/-- **The derivative of a branch is the logarithmic derivative.**  Wherever a holomorphic `f`
satisfies `exp ∘ f = g` on an open set, `f' = g' / g` there.  This is what makes a branch of the
logarithm useful even though `exp` determines it only up to `2πi ℤ`: the ambiguity is a locally
constant additive one, so it disappears on differentiating. -/
theorem deriv_eq_logDeriv_of_eqOn_exp_comp {U : Set ℂ} (hUo : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (h : EqOn (Complex.exp ∘ f) g U) {z : ℂ} (hz : z ∈ U) :
    deriv f z = logDeriv g z := by
  have hfz : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hUo.mem_nhds hz)
  have heq : (Complex.exp ∘ f) =ᶠ[nhds z] g :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ h hw
  rw [← (logDeriv_congr_nhds heq).eq_of_nhds, logDeriv_comp Complex.differentiableAt_exp hfz,
    Complex.logDeriv_exp]
  simp

/-- **Uniqueness of continuous branches of the logarithm.** On a preconnected set `s`, two
continuous maps `L₁, L₂ : X → ℂ` whose compositions with `Complex.exp` agree on `s` and that agree
at one point `x₀ ∈ s` agree throughout `s`. -/
theorem _root_.ContinuousOn.eqOn_of_eqOn_exp_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    {L₁ L₂ : X → ℂ} (hL₁ : ContinuousOn L₁ s) (hL₂ : ContinuousOn L₂ s) (hs : IsPreconnected s)
    (heq : EqOn (Complex.exp ∘ L₁) (Complex.exp ∘ L₂) s) {x₀ : X} (hx₀ : x₀ ∈ s)
    (hx₀_eq : L₁ x₀ = L₂ x₀) : EqOn L₁ L₂ s :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hs hL₁ hL₂ (fun _ hx ↦ Subtype.ext (heq hx))
    hx₀ hx₀_eq


end TauCeti

#print axioms TauCeti.exists_differentiableOn_eqOn_exp_comp
#print axioms ContinuousOn.eqOn_of_eqOn_exp_comp

