module

public import CatalanCore.Uniform.Decay.Machine.Eval.CurveSubst
public import CatalanCore.Uniform.Decay.Machine.Eval.Chart

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G1-inf: the chart of an end at infinity, on the inverted curve

A ray `z = a + t d` (`t ∈ [0,∞)`, `d` the leg's direction) is inverted by `z = a + d/w`, `y = v w^{-κ}`
(`CurvePoly.substRay`): `w = 1/t` is REAL and the ray tail `t ≥ T₀` is the chord of the `w`-plane from `w₀ = 1/T₀`
to `0`, `w(u) = w₀ (1 - u)`, `u ∈ [0, 1)`. The cut-off variable of `Realisation.integral` is `ε = 1/T`, i.e. the
chord coordinate `w` itself. So an end at infinity is an ordinary finite chord end (`EndChart` with `a = 0`,
`kap = w₀`, `invZ = false`) of the inverted form `CurveForm.rayInverted`; `TailData`, `EndChart.valid`,
`chart_branch`, `end_limit`, `integrandGerm?` apply unchanged to it.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine

variable {n : ℕ}

/-- the inverted form: `P.substRay`, and `R(a + d/w, v w^{-κ}) · (-d/w²)` (`dz = -d dw/w²`). -/
def _root_.CatalanCore.Uniform.Decay.Machine.CurveForm.rayInverted (f : CurveForm n) (a d : ClosedFormComplexExpr n) (κ : ℤ) : CurveForm n :=
  { f with poly := f.poly.substRay a d κ, secondDerivative := f.secondDerivative.substRay a d κ }

/-- the inverted tail of a ray from the cut `T₀ = 1/w₀`: the chord from `w₀` to `0`. -/
def _root_.CatalanCore.Uniform.Decay.Machine.LegSpec.rayChord (w₀ : ℚ) : LegSpec n := ⟨.chord, cexprOfQ w₀ 0, cexprOfQ 0 0⟩

/-- the chart of the end at infinity (marking selector `atInfinity κ v0 e k`): the finite chart of the inverted
form at the place `(w, v) = (0, v0)`. -/
def _root_.CatalanCore.Uniform.Decay.Machine.EndChart.atInfinity (κ : ℤ) (v0 : ClosedFormComplexExpr n) (w₀ : ℚ)
    (e k : ℕ) : EndChart n :=
  ⟨false, κ, false, cexprOfQ 0 0, v0, e, k, true, cexprOfQ w₀ 0⟩

/-- the chord coordinate `w = w₀ (1 - u)` and the ray parameter `T = 1/w`. -/
noncomputable def invW (w₀ : ℚ) (u : ℝ) : ℝ := (w₀ : ℝ) * (1 - u)
noncomputable def invT (w₀ : ℚ) (u : ℝ) : ℝ := (invW w₀ u)⁻¹

/-- the ray lift transported to the chord: `v = y w^κ`, `F'`, `F` composed with `T`. -/
noncomputable def rayLift (w₀ : ℚ) (κ : ℤ) (s : SheetLift) : SheetLift :=
  ⟨fun u => s.y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ, fun u => s.value (invT w₀ u),
    fun u => s.phase (invT w₀ u)⟩

theorem invW_pos {w₀ : ℚ} (hw₀ : 0 < w₀) {u : ℝ} (hu : u < 1) : 0 < invW w₀ u := by
  unfold invW
  have : (0 : ℝ) < w₀ := by exact_mod_cast hw₀
  nlinarith

theorem rayChord_point (w₀ : ℚ) (x : Fin n → ℝ) (u : ℝ) :
    (((LegSpec.rayChord w₀ : LegSpec n)).at x).point u = ((invW w₀ u : ℝ) : ℂ) := by
  rw [Leg.point_eq]
  apply Complex.ext <;>
    simp [LegSpec.at, LegSpec.rayChord, Leg.velocity, cpt_cexprOfQ, invW] <;> ring

theorem rayChord_velocity (w₀ : ℚ) (x : Fin n → ℝ) :
    (((LegSpec.rayChord w₀ : LegSpec n)).at x).velocity = -((w₀ : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [LegSpec.at, LegSpec.rayChord, Leg.velocity, cpt_cexprOfQ]

theorem invW_ne {w₀ : ℚ} (hw₀ : 0 < w₀) {u : ℝ} (hu : u < 1) : ((invW w₀ u : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (invW_pos hw₀ hu).ne'

theorem invT_cast {w₀ : ℚ} (u : ℝ) : ((invT w₀ u : ℝ) : ℂ) = ((invW w₀ u : ℝ) : ℂ)⁻¹ := by
  unfold invT; push_cast; rfl

theorem invT_pos {w₀ : ℚ} (hw₀ : 0 < w₀) {u : ℝ} (hu : u < 1) : 0 < invT w₀ u :=
  inv_pos.mpr (invW_pos hw₀ hu)

/-- `T` is strictly increasing in `u` below `1`: the chord parameter beyond the hand-off is the ray tail. -/
theorem invT_lt {w₀ : ℚ} (hw₀ : 0 < w₀) {u v : ℝ} (huv : u < v) (hv : v < 1) : invT w₀ u < invT w₀ v := by
  unfold invT
  have h1 : 0 < invW w₀ v := invW_pos hw₀ hv
  have h2 : invW w₀ v < invW w₀ u := by
    unfold invW
    have : (0 : ℝ) < w₀ := by exact_mod_cast hw₀
    nlinarith
  exact inv_strictAnti₀ h1 h2

/-- the lift hypotheses transfer: a simple root of `P` along the ray tail (`T > T₀`) is a simple root of the
inverted curve along the chord. -/
theorem rayLift_hs (f : CurveForm n) (a d : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ) {w₀ : ℚ}
    (hw₀ : 0 < w₀) {t₀ : ℝ} (ht0 : t₀ < 1) (s : SheetLift)
    (hs : ∀ T : ℝ, invT w₀ t₀ < T →
      f.poly.eval x (cpt x a + cpt x d * (T : ℂ)) (s.y T) = 0 ∧
      (f.poly.pder .y).eval x (cpt x a + cpt x d * (T : ℂ)) (s.y T) ≠ 0) :
    ∀ u ∈ Set.Ioo t₀ 1,
      (f.rayInverted a d κ).poly.eval x ((((LegSpec.rayChord w₀ : LegSpec n)).at x).point u)
        ((rayLift w₀ κ s).y u) = 0 ∧
      ((f.rayInverted a d κ).poly.pder .y).eval x ((((LegSpec.rayChord w₀ : LegSpec n)).at x).point u)
        ((rayLift w₀ κ s).y u) ≠ 0 := by
  intro u hu
  have hw := invW_ne hw₀ hu.2
  have hT : invT w₀ t₀ < invT w₀ u := invT_lt hw₀ hu.1 hu.2
  obtain ⟨h1, h2⟩ := hs _ hT
  have hc : ((rayLift w₀ κ s).y u) * ((invW w₀ u : ℝ) : ℂ) ^ (-κ) = s.y (invT w₀ u) := by
    show s.y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ * ((invW w₀ u : ℝ) : ℂ) ^ (-κ) = _
    rw [mul_assoc, ← zpow_add₀ hw, add_neg_cancel, zpow_zero, mul_one]
  have hz : cpt x a + cpt x d * ((invW w₀ u : ℝ) : ℂ)⁻¹ = cpt x a + cpt x d * ((invT w₀ u : ℝ) : ℂ) := by
    rw [invT_cast]
  simp only [CurveForm.rayInverted, rayChord_point]
  refine ⟨?_, ?_⟩
  · rw [CurvePoly.substRay_branch _ _ _ _ x hw, hc, hz]; exact h1
  · rw [CurvePoly.substRay_pder_y _ _ _ _ x hw, hc, hz]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hw) (zpow_ne_zero _ hw)) h2

theorem rayLift_cont {w₀ : ℚ} (hw₀ : 0 < w₀) (κ : ℤ) {t₀ : ℝ} (ht0 : t₀ < 1) (s : SheetLift)
    (hsc : ContinuousOn s.y (Set.Ioi (invT w₀ t₀))) :
    ContinuousOn (rayLift w₀ κ s).y (Set.Ioo t₀ 1) := by
  have hT : ContinuousOn (invT w₀) (Set.Ioo t₀ 1) := by
    intro u hu
    have hw : invW w₀ u ≠ 0 := (invW_pos hw₀ hu.2).ne'
    have : ContinuousAt (invT w₀) u := by
      unfold invT invW
      exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id))).inv₀ hw
    exact this.continuousWithinAt
  have h1 : ContinuousOn (fun u => s.y (invT w₀ u)) (Set.Ioo t₀ 1) :=
    hsc.comp hT (fun u hu => invT_lt hw₀ hu.1 hu.2)
  have h2 : ContinuousOn (fun u : ℝ => ((invW w₀ u : ℝ) : ℂ) ^ κ) (Set.Ioo t₀ 1) := by
    intro u hu
    have hw := invW_ne hw₀ hu.2
    have : ContinuousAt (fun u : ℝ => ((invW w₀ u : ℝ) : ℂ) ^ κ) u := by
      have hc : Continuous (fun u : ℝ => ((invW w₀ u : ℝ) : ℂ)) := by
        unfold invW; fun_prop
      exact ContinuousAt.zpow₀ hc.continuousAt κ (Or.inl hw)
    exact this.continuousWithinAt
  exact h1.mul h2

/-- the chord density of the inverted form is the ray density times `w₀ / w²`. -/
theorem ray_density_eq (f : CurveForm n) (a d : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ) {w₀ : ℚ}
    (hw₀ : 0 < w₀) (s : SheetLift) {u : ℝ} (hu : u < 1) :
    (f.rayInverted a d κ).secondDerivative.value x ((((LegSpec.rayChord w₀ : LegSpec n)).at x).point u)
        ((rayLift w₀ κ s).y u) * (((LegSpec.rayChord w₀ : LegSpec n)).at x).velocity =
      (f.secondDerivative.value x (cpt x a + cpt x d * ((invT w₀ u : ℝ) : ℂ)) (s.y (invT w₀ u)) * cpt x d) *
        (((w₀ : ℝ) : ℂ) / ((invW w₀ u : ℝ) : ℂ) ^ 2) := by
  have hw := invW_ne hw₀ hu
  have hc : ((rayLift w₀ κ s).y u) * ((invW w₀ u : ℝ) : ℂ) ^ (-κ) = s.y (invT w₀ u) := by
    show s.y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ * ((invW w₀ u : ℝ) : ℂ) ^ (-κ) = _
    rw [mul_assoc, ← zpow_add₀ hw, add_neg_cancel, zpow_zero, mul_one]
  have hz : cpt x a + cpt x d * ((invW w₀ u : ℝ) : ℂ)⁻¹ = cpt x a + cpt x d * ((invT w₀ u : ℝ) : ℂ) := by
    rw [invT_cast]
  simp only [CurveForm.rayInverted, rayChord_point, rayChord_velocity]
  rw [CurveFun.substRay_value _ _ _ _ x hw, hc, hz]
  field_simp

/-! ### The hand-off between the original tube and the inverted chord, and the chart's guard -/

/-- the junction at the rational chord point `u` (`w = w₀ (1 - u) = q`): the ball of `v = y w^κ` from a ball of
the original tube's `y`. -/
def rayVBall (S : ℕ) (κ : ℤ) (q : ℚ) (Y : FBall) : Option FBall :=
  let wb := FBall.ofFrac S q.num q.den
  if 0 ≤ κ then some (FBall.mul S Y (FBall.pow S wb κ.toNat))
  else (FBall.inv? S wb).map fun iw => FBall.mul S Y (FBall.pow S iw (-κ).toNat)

theorem rayVBall_sound {S : ℕ} (hS : 0 < S) {κ : ℤ} {q : ℚ} {Y V : FBall} {yv : ℂ}
    (hY : Y.Contains S yv) (h : rayVBall S κ q Y = some V) : V.Contains S (yv * ((q : ℚ) : ℂ) ^ κ) := by
  unfold rayVBall at h
  have hw := ofFrac_rat_sound hS q
  by_cases hκ : 0 ≤ κ
  · rw [if_pos hκ] at h
    obtain rfl := Option.some.inj h
    have := FBall.mul_sound hS hY (FBall.pow_sound hS hw κ.toNat)
    rwa [← zpow_natCast, Int.toNat_of_nonneg hκ] at this
  · rw [if_neg hκ] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨iw, hiw, rfl⟩ := h
    obtain ⟨hq0, hiwc⟩ := FBall.inv?_sound hS hw hiw
    have := FBall.mul_sound hS hY (FBall.pow_sound hS hiwc (-κ).toNat)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow', neg_neg] at this
    exact this

theorem invW_ratCast (w₀ u : ℚ) : ((invW w₀ (u : ℝ) : ℝ) : ℂ) = (((w₀ * (1 - u) : ℚ)) : ℂ) := by
  unfold invW; push_cast; ring

/-- the chart of the end at infinity passes the chord guard of `EndChart.tauStar?` exactly when `1 ≤ e`
(the chord `w₀ → 0` finishes at the chart centre `0`, the chart is finite and not `y`-inverted). -/
theorem atInfinity_tauGuard (κ : ℤ) (v0 : ClosedFormComplexExpr n) (w₀ : ℚ) (e k : ℕ) :
    (EndChart.atInfinity κ v0 w₀ e k).tauGuard (LegSpec.rayChord w₀) = decide (1 ≤ e) := by
  have h : (cexprOfQ (n := n) 0 0).eqCheck (cexprOfQ 0 0) = true := by
    simp [ClosedFormComplexExpr.eqCheck, cexprOfQ, CandidatePolynomial.normalize, CandidatePolynomial.neg,
      CandidatePolynomial.insert]
  simp [EndChart.tauGuard, EndChart.atInfinity, LegSpec.rayChord, h]
  exact decide_eq_decide.mpr Iff.rfl

theorem atInfinity_curve (κ : ℤ) (v0 : ClosedFormComplexExpr n) (w₀ : ℚ) (e k : ℕ) (P : CurvePoly n) :
    (EndChart.atInfinity κ v0 w₀ e k).curve P = P := by
  simp [EndChart.curve, EndChart.atInfinity]

theorem atInfinity_differential (κ : ℤ) (v0 : ClosedFormComplexExpr n) (w₀ : ℚ) (e k : ℕ) (R : CurveFun n) :
    (EndChart.atInfinity κ v0 w₀ e k).differential R = R := by
  simp [EndChart.differential, EndChart.atInfinity]

end CatalanCore.Uniform.Decay.Machine.Eval
