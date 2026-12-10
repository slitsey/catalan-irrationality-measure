module

public import CatalanCore.Uniform.Decay.Machine.CurveCalculus
public import CatalanCore.Uniform.Decay.Machine.Period.Lift
public import CatalanCore.Uniform.Decay.Machine.Period.Surface
public import CatalanCore.Uniform.Decay.Machine.Eval.ReduceLink
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!# DF05 fast paths: the lift is differentiable (the link ev-reduce asked for)

`LiftAdmissible` records continuity of `s.y` and the root equation with `P_y ≠ 0` at every interior point.
Here the complex inverse function theorem applied to `G(z, y) = (z, P(z, y))` gives, at every such point, an
analytic local branch `Y` of the curve, which the lift follows on a neighbourhood (continuity). So `s.y` is
differentiable along the leg and every `CurveFun` has the chain-rule derivative `surfaceDeriv .z` along it.
-/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology

variable {n : ℕ}

/-- `P` is smooth as a function of `(z, y)`. -/
theorem CurvePoly.contDiff_eval (P : CurvePoly n) (x : Fin n → ℝ) {m : WithTop ℕ∞} :
    ContDiff ℂ m (fun p : ℂ × ℂ => P.eval x p.1 p.2) := by
  unfold CurvePoly.eval
  refine ContDiff.sum fun k _ => ?_
  have h1 : ContDiff ℂ m (fun z : ℂ => cpolyAt (P.coeff k) x z) :=
    Differentiable.contDiff (fun z => (hasDerivAt_cpolyAt_z (P.coeff k) x z).differentiableAt)
  exact (h1.comp contDiff_fst).mul (contDiff_snd.pow _)

/-- The Fréchet derivative of `P` in `(z, y)`: `P_z dz + P_y dy`. -/
theorem CurvePoly.hasFDerivAt_eval (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ => P.eval x p.1 p.2)
      (((P.pder .z).eval x z y) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((P.pder .y).eval x z y) • ContinuousLinearMap.snd ℂ ℂ ℂ) (z, y) := by
  have hc : ContDiff ℂ 1 (fun p : ℂ × ℂ => P.eval x p.1 p.2) := P.contDiff_eval x
  have hd : HasFDerivAt (fun p : ℂ × ℂ => P.eval x p.1 p.2)
      (fderiv ℂ (fun p : ℂ × ℂ => P.eval x p.1 p.2) (z, y)) (z, y) :=
    ((hc.differentiable one_ne_zero) (z, y)).hasFDerivAt
  set D := fderiv ℂ (fun p : ℂ × ℂ => P.eval x p.1 p.2) (z, y) with hD
  have h1 : D (1, 0) = (P.pder .z).eval x z y := by
    have hpath : HasDerivAt (fun w : ℂ => ((w, y) : ℂ × ℂ)) ((1, 0) : ℂ × ℂ) z :=
      (hasDerivAt_id' z).prodMk (hasDerivAt_const z y)
    have hc2 : HasDerivAt (fun w : ℂ => P.eval x w y) (D (1, 0)) z := HasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => ((w, y) : ℂ × ℂ)) z hd hpath
    exact hc2.unique (P.hasDerivAt_eval_z x z y)
  have h2 : D (0, 1) = (P.pder .y).eval x z y := by
    have hpath : HasDerivAt (fun w : ℂ => ((z, w) : ℂ × ℂ)) ((0, 1) : ℂ × ℂ) y :=
      (hasDerivAt_const y z).prodMk (hasDerivAt_id' y)
    have hc2 : HasDerivAt (fun w : ℂ => P.eval x z w) (D (0, 1)) y := HasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => ((z, w) : ℂ × ℂ)) y hd hpath
    exact hc2.unique (P.hasDerivAt_eval_y x z y)
  have hDeq : D = ((P.pder .z).eval x z y) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      ((P.pder .y).eval x z y) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
    have hab : ((a, b) : ℂ × ℂ) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    calc D (a, b) = D (a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ))) := by rw [← hab]
      _ = a • D (1, 0) + b • D (0, 1) := by rw [map_add, map_smul, map_smul]
      _ = _ := by
        rw [h1, h2]
        first | (simp; done) | (simp; ring)
  rw [← hDeq]
  exact hd

/-- An analytic local branch of the curve at a simple root. -/
theorem CurvePoly.exists_localBranch (P : CurvePoly n) (x : Fin n → ℝ) {z0 y0 : ℂ}
    (h0 : P.eval x z0 y0 = 0) (hy : (P.pder .y).eval x z0 y0 ≠ 0) :
    ∃ Y : ℂ → ℂ, DifferentiableAt ℂ Y z0 ∧ Y z0 = y0 ∧
      (∀ᶠ z' in 𝓝 z0, P.eval x z' (Y z') = 0) ∧
      (∀ᶠ p in 𝓝 (z0, y0), P.eval x p.1 p.2 = 0 → p.2 = Y p.1) := by
  set Pz := (P.pder .z).eval x z0 y0 with hPz
  set Py := (P.pder .y).eval x z0 y0 with hPy
  let F : ℂ × ℂ → ℂ := fun p => P.eval x p.1 p.2
  let G : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, F p)
  let A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (Pz • ContinuousLinearMap.fst ℂ ℂ ℂ + Py • ContinuousLinearMap.snd ℂ ℂ ℂ)
  let B : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (Py⁻¹ • (ContinuousLinearMap.snd ℂ ℂ ℂ - Pz • ContinuousLinearMap.fst ℂ ℂ ℂ))
  have hAB : Function.LeftInverse B A := by
    rintro ⟨a, b⟩
    refine Prod.ext (by simp [A, B]) ?_
    first | (simp [A, B]; done) | (simp [A, B]; field_simp; done) | (simp [A, B]; field_simp; ring)
  have hBA : Function.RightInverse B A := by
    rintro ⟨a, c⟩
    refine Prod.ext (by simp [A, B]) ?_
    first | (simp [A, B]; done) | (simp [A, B]; field_simp; done) | (simp [A, B]; field_simp; ring)
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.equivOfInverse A B hAB hBA
  have hF : HasFDerivAt F (Pz • ContinuousLinearMap.fst ℂ ℂ ℂ + Py • ContinuousLinearMap.snd ℂ ℂ ℂ)
      (z0, y0) := P.hasFDerivAt_eval x z0 y0
  have hG0 : HasFDerivAt G A (z0, y0) := hasFDerivAt_fst.prodMk hF
  have hG : HasFDerivAt G (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z0, y0) := hG0
  have hcd : ContDiffAt ℂ 1 G (z0, y0) :=
    (contDiff_fst.prodMk (P.contDiff_eval x)).contDiffAt
  have hs : HasStrictFDerivAt G (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z0, y0) :=
    hcd.hasStrictFDerivAt hG one_ne_zero
  set g := hs.localInverse G e (z0, y0) with hgdef
  have hGp : G (z0, y0) = (z0, 0) := by simp [G, F, h0]
  have hleft : ∀ᶠ p in 𝓝 (z0, y0), g (G p) = p := hs.eventually_left_inverse
  have hright : ∀ᶠ q in 𝓝 (z0, (0 : ℂ)), G (g q) = q := by
    have := hs.eventually_right_inverse
    rwa [hGp] at this
  have hgd : HasFDerivAt g (e.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z0, 0) := by
    have := hs.to_localInverse.hasFDerivAt
    rwa [hGp] at this
  have hline : HasDerivAt (fun w : ℂ => ((w, (0 : ℂ)) : ℂ × ℂ)) ((1, 0) : ℂ × ℂ) z0 :=
    (hasDerivAt_id' z0).prodMk (hasDerivAt_const z0 (0 : ℂ))
  have hcomp1 := HasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => ((w, (0 : ℂ)) : ℂ × ℂ)) z0 hgd hline
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := g ∘ fun w : ℂ => ((w, (0 : ℂ)) : ℂ × ℂ)) z0
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt hcomp1
  have hlinecont : Tendsto (fun z' : ℂ => ((z', (0 : ℂ)) : ℂ × ℂ)) (𝓝 z0) (𝓝 (z0, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  refine ⟨fun z' => (g (z', 0)).2, hcomp.differentiableAt, ?_, ?_, ?_⟩
  · have h1 : g (G (z0, y0)) = (z0, y0) := hleft.self_of_nhds
    rw [hGp] at h1
    simp [h1]
  · filter_upwards [hlinecont.eventually hright] with z' hz'
    have h1 : (g (z', 0)).1 = z' := by simpa [G] using congrArg Prod.fst hz'
    have h2 : P.eval x (g (z', 0)).1 (g (z', 0)).2 = 0 := by simpa [G, F] using congrArg Prod.snd hz'
    rw [h1] at h2
    exact h2
  · filter_upwards [hleft] with p hp hp0
    have hGp' : G p = (p.1, 0) := by simp [G, F, hp0]
    rw [hGp'] at hp
    have := congrArg Prod.snd hp
    simpa using this.symm

/-- The lift follows the local branch on a neighbourhood of every interior point. -/
theorem CurveForm.LiftAdmissible.eventually_branch {f : CurveForm n} {x : Fin n → ℝ} {l : Leg}
    {s : SheetLift} (hs : f.LiftAdmissible x l s) {t : ℝ} (ht : t ∈ l.interior) :
    ∃ Y : ℂ → ℂ, DifferentiableAt ℂ Y (l.point t) ∧ Y (l.point t) = s.y t ∧
      (∀ᶠ z' in 𝓝 (l.point t), f.poly.eval x z' (Y z') = 0) ∧
      ∀ᶠ t' in 𝓝 t, s.y t' = Y (l.point t') := by
  obtain ⟨hc, hk, -, -⟩ := hs
  obtain ⟨hroot, hpy, -, -⟩ := hk t ht
  obtain ⟨Y, hYd, hY0, hYr, hYu⟩ := f.poly.exists_localBranch x hroot hpy
  refine ⟨Y, hYd, hY0, hYr, ?_⟩
  have hint : l.interior ∈ 𝓝 t := l.isOpen_interior.mem_nhds ht
  have hcont : Tendsto (fun t' => ((l.point t', s.y t') : ℂ × ℂ)) (𝓝 t) (𝓝 (l.point t, s.y t)) :=
    ((l.continuous_point.continuousAt).prodMk (hc.continuousAt hint)).tendsto
  filter_upwards [hcont.eventually hYu, hint] with t' h1 h2
  exact h1 (hk t' h2).1

/-- The lift is differentiable along the leg. -/
theorem CurveForm.LiftAdmissible.hasDerivAt_y {f : CurveForm n} {x : Fin n → ℝ} {l : Leg}
    {s : SheetLift} (hs : f.LiftAdmissible x l s) {t : ℝ} (ht : t ∈ l.interior) :
    ∃ y' : ℂ, HasDerivAt s.y y' t := by
  obtain ⟨Y, hYd, -, -, hev⟩ := hs.eventually_branch ht
  have h := hYd.hasDerivAt.scomp t (Eval.legPoint_hasDerivAt l t)
  exact ⟨_, h.congr_of_eventuallyEq hev⟩

theorem CurveForm.LiftAdmissible.differentiableAt_y {f : CurveForm n} {x : Fin n → ℝ} {l : Leg}
    {s : SheetLift} (hs : f.LiftAdmissible x l s) {t : ℝ} (ht : t ∈ l.interior) :
    DifferentiableAt ℝ s.y t :=
  (hs.hasDerivAt_y ht).elim fun _ h => h.differentiableAt

/-- The chain rule along the lift: `d/dt R(z(t), y(t)) = (D_z R)(z(t), y(t)) · z'(t)`. -/
theorem CurveForm.LiftAdmissible.hasDerivAt_curveFun {f : CurveForm n} {x : Fin n → ℝ} {l : Leg}
    {s : SheetLift} (hs : f.LiftAdmissible x l s) (R : CurveFun n) {t : ℝ} (ht : t ∈ l.interior)
    (hD : R.den.eval x (l.point t) (s.y t) ≠ 0) :
    HasDerivAt (fun t' => R.value x (l.point t') (s.y t'))
      ((R.surfaceDeriv f.poly .z).value x (l.point t) (s.y t) * l.velocity) t := by
  obtain ⟨Y, hYd, hY0, hYr, hev⟩ := hs.eventually_branch ht
  obtain ⟨-, hk, -, -⟩ := hs
  obtain ⟨hroot, hpy, -, -⟩ := hk t ht
  have hspec := CurveFun.surfaceDeriv_spec_z_proved f.poly R hroot hpy hD Y hYr hYd hY0
  have h := hspec.scomp t (Eval.legPoint_hasDerivAt l t)
  have hev2 : (fun t' => R.value x (l.point t') (s.y t')) =ᶠ[𝓝 t]
      ((fun z' => R.value x z' (Y z')) ∘ l.point) := by
    filter_upwards [hev] with t' h1
    simp only [Function.comp]
    rw [h1]
  refine (h.congr_of_eventuallyEq hev2).congr_deriv ?_
  rw [smul_eq_mul, mul_comm]

end CatalanCore.Uniform.Decay.Machine
