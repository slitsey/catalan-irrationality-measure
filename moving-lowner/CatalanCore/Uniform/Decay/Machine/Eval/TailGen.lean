module

public import CatalanCore.Uniform.Decay.Machine.Eval.TailWire
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireFP
public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurentSeg
public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurentBound

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# The tail contribution, generic in the end (chord end or end at infinity)

A tail is reparametrised by the chart radius `ρ ∈ (0, 1]`: the leg parameter is `T ρ` (`1 - c ρ^e` at a chord
end, `t₁ ρ^{-e}` at a ray end), `jac ρ > 0` is `-dT/dρ`, the cut-off integral `∫_a^{cut ε} G` is the finite-part
datum. Everything below (the jet, its soundness core, the ball of every differential and its soundness) is stated
once for such a reparametrisation; `TailWireJet`/`TailWireLog` instantiate it for chord ends, `TailWireRay` for
ends at infinity.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

/-- The computed chart jet of a tail: germs of `-F'' dz`, `F'`, the radial polynomials `zρ`, `z`, `F' dz`. -/
structure TailJet where
  A2 : LogLaurent
  AV : LogLaurent
  zd : LogLaurent
  zA : LogLaurent
  A1 : LogLaurent
  lc : FBall

/-- The jet from the germ `A0` of the pulled-back `F'' dz`, the ball `f1 ∋ F'` at the start of the tail, the
germs of `zρ` and `z` (given the number `K` of terms to carry) and the log ball. -/
def TailJet.mk? (S e : ℕ) (A0 : LogLaurent) (f1 : FBall) (zd zA : ℕ → LogLaurent) (lc : FBall) :
    Option TailJet :=
  let A2 := A0.neg
  let AV := A2.primitive (A2.endConst S f1)
  let K := max (AV.maxLen + 2) (e + 1)
  if decide (0 ≤ A2.ord) && decide (0 < e) then some ⟨A2, AV, zd K, zA K, AV.mul S (zd K), lc⟩ else none

/-- index of the first coefficient ball of the log-free part that excludes `0` -/
def leadIdx (A : LogLaurent) : ℕ :=
  ((List.range (A.ser 0).len).find? fun i => ((A.ser 0).get i).ne0).getD 0

theorem TailJet.mk?_e_pos {S e : ℕ} {A0 : LogLaurent} {f1 : FBall} {zd zA : ℕ → LogLaurent} {lc : FBall}
    {J : TailJet} (h : TailJet.mk? S e A0 f1 zd zA lc = some J) : 0 < e := by
  unfold TailJet.mk? at h
  dsimp only at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  exact hc.2

/-- Soundness core of the jet: from the germ of `g0 = pulled-back F'' dz`, the function `V = F'` of the radius
(continuous on `(0, 1]`, derivative `-g0`), and the germs of `zρ`, `z`. -/
theorem TailJet.mk?_sound {S e : ℕ} (hS : 0 < S) {A0 : LogLaurent} {f1 : FBall} {zd zA : ℕ → LogLaurent}
    {lc : FBall} {J : TailJet} (h : TailJet.mk? S e A0 f1 zd zA lc = some J) {g0 V zρ zf : ℝ → ℂ}
    (hA0 : A0.Represents S g0) (hVc : ContinuousOn V (Set.Ioc 0 1))
    (hVd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (-(g0 ρ)) ρ) (hf1 : f1.Contains S (V 1))
    (hzd : ∀ K, e + 1 ≤ K → (zd K).Represents S zρ) (hzA : ∀ K, e + 1 ≤ K → (zA K).Represents S zf) :
    0 ≤ J.A2.ord ∧ 0 < e ∧ J.AV.Represents S V ∧ J.zd.Represents S zρ ∧ J.zA.Represents S zf ∧
      J.A1.Represents S (fun ρ => V ρ * zρ ρ) ∧ J.lc = lc := by
  unfold TailJet.mk? at h
  dsimp only at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  obtain ⟨hord2, he⟩ := hc
  obtain rfl := Option.some.inj h
  obtain ⟨a, ha⟩ := represents_neg hA0
  have hprim := primitiveOf_of_hasDeriv hS ha hord2 hVc hVd hf1
  have hAV := represents_primitive hS hprim hord2
  have hK : e + 1 ≤ max ((A0.neg.primitive (A0.neg.endConst S f1)).maxLen + 2) (e + 1) := le_max_right _ _
  have hzd' := hzd _ hK
  exact ⟨hord2, he, hAV, hzd', hzA _ hK, represents_mul hS hAV hzd', rfl⟩

/-! ### The finite-part principle of a reparametrisation -/

/-- A reparametrisation of a tail by the chart radius: `T` the leg parameter, `jac = -T'`, `a = T 1` the start
of the tail, `cut ε` the upper limit of the cut-off integral, `J` the range, `lcv` the number whose logarithm the
end ball encloses. The finite part of `∫_a^{cut ε} G` of a continuous `G` whose pull-back is a represented germ. -/
def TailFP (S e : ℕ) (T jac : ℝ → ℝ) (a : ℝ) (cut : ℝ → ℝ) (Jr : Set ℝ) (lcv : ℝ) : Prop :=
  ∀ (G : ℝ → ℂ) (B : LogLaurent) (h : ℝ → ℂ) (lc : FBall), ContinuousOn G Jr → B.Represents S h →
    0 ≤ B.ord → B.logFreeCheck = true → (∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ((jac ρ : ℝ) : ℂ) * G (T ρ) = h ρ) →
    lc.Contains S (Real.log lcv) →
    ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE e (fun ε => ∫ t in a..cut ε, G t) P r L ∧
      (B.finitePartBall S e lc).Contains S L

/-! ### The ball of every differential from the jet -/

/-- The finite-part ball of the tail of `F' dz`, `z^k F' dz`, `F dz` from the jet and `f0 ∋ F` at the start of
the tail; `none` (the row abstains) unless every computed check passes. -/
def tailBallOfJet? (S e : ℕ) (J : TailJet) (d : ClosedFormDifferential) (f0 : FBall) : Option FBall :=
  match d with
  | .phaseDerivative =>
    if decide (0 ≤ J.A1.ord) && J.A1.logFreeCheck then some (J.A1.finitePartBall S e J.lc) else none
  | .phaseDerivativeMoment k =>
    let B := (J.zA.pow S k).mul S J.A1
    if decide (0 ≤ B.ord) && B.logFreeCheck then some (B.finitePartBall S e J.lc) else none
  | .phase =>
    let AΦ := J.A1.primitive (J.A1.endConst S (FBall.neg f0))
    let B := (AΦ.mul S J.zd).neg
    if decide (0 ≤ J.A1.ord) && decide (0 ≤ B.ord) && B.logFreeCheck then
      some (B.finitePartBall S e J.lc) else none
  | .logarithmicPhaseDerivative => none

/-- The finite-part ball of the tail of `dF / F`: `F ≠ 0` on the whole tail is certified by the lower-bound
check of the germ of `Φ = -F` (leading-term dominance), and `F'/F dz` is represented by `-(F' dz · Φ⁻¹)`. -/
def tailLogOfJet? (S e : ℕ) (J : TailJet) (f0 : FBall) : Option FBall :=
  let AΦ := J.A1.primitive (J.A1.endConst S (FBall.neg f0))
  (lowerBound? S AΦ (leadIdx AΦ)).bind fun m =>
    (AΦ.inv? S m (leadIdx AΦ)).bind fun AI =>
      let B := (J.A1.mul S AI).neg
      if decide (0 ≤ J.A1.ord) && decide (leadIdx AΦ ≤ AΦ.q) && decide (0 ≤ B.ord) && B.logFreeCheck then
        some (B.finitePartBall S e J.lc) else none

/-- The tail ball of every differential from the jet. -/
def tailBallOfJetAll? (S e : ℕ) (J : TailJet) (d : ClosedFormDifferential) (f0 : FBall) : Option FBall :=
  match d with
  | .logarithmicPhaseDerivative => tailLogOfJet? S e J f0
  | _ => tailBallOfJet? S e J d f0

theorem exists_radius {e : ℕ} (he : 0 < e) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, ρ ^ e = x := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨x ^ ((e : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos hx0 _, Real.rpow_le_one hx0.le hx1 (inv_pos.mpr he').le⟩, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, inv_mul_cancel₀ he'.ne', Real.rpow_one]

theorem one_le_zpow_of_nonpos' {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {k : ℤ} (hk : k ≤ 0) : 1 ≤ ρ ^ k := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
  rw [hm, zpow_neg, zpow_natCast]
  exact one_le_inv_iff₀.mpr ⟨pow_pos h0 m, pow_le_one₀ h0.le h1⟩

section sound

variable {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (s : SheetLift)
  (T jac : ℝ → ℝ) (a : ℝ) (cut : ℝ → ℝ) (Jr : Set ℝ) (lcv : ℝ) {e : ℕ}

include hS

/-- Soundness of `tailBallOfJet?` for `F' dz`, `z^k F' dz`, `F dz`. -/
theorem tailBallOfJet_sound (hfp : TailFP S e T jac a cut Jr lcv) {J : TailJet}
    (hzd : J.zd.Represents S (fun ρ => ((jac ρ : ℝ) : ℂ) * l.velocity))
    (hzA : J.zA.Represents S (fun ρ => l.point (T ρ)))
    (hA1 : J.A1.Represents S (fun ρ => s.value (T ρ) * (((jac ρ : ℝ) : ℂ) * l.velocity)))
    (hlc : J.lc.Contains S (Real.log lcv))
    (hv : ContinuousOn s.value Jr) (hph : ContinuousOn s.phase Jr)
    (hΦc : ContinuousOn (fun ρ => -s.phase (T ρ)) (Set.Ioc 0 1))
    (hΦd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => -s.phase (T ρ))
      (s.value (T ρ) * (((jac ρ : ℝ) : ℂ) * l.velocity)) ρ)
    (hT1 : T 1 = a) (d : ClosedFormDifferential) {f0 B : FBall}
    (hB : tailBallOfJet? S e J d f0 = some B) (hf0 : f0.Contains S (s.phase a))
    (hd : d ≠ ClosedFormDifferential.logarithmicPhaseDerivative) :
    ∃ (P : Polynomial ℂ) (r L : ℂ),
      HasFinitePartE e (fun ε => ∫ t in a..cut ε, f.density x d l s t) P r L ∧ B.Contains S L := by
  cases d with
  | phaseDerivative =>
    unfold tailBallOfJet? at hB
    dsimp only at hB
    split_ifs at hB with hcond
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
    injection hB with hB; subst hB
    have hG : ContinuousOn (fun t => f.density x ClosedFormDifferential.phaseDerivative l s t) Jr := by
      have : (fun t => f.density x ClosedFormDifferential.phaseDerivative l s t) =
          fun t => s.value t * l.velocity := by funext t; simp [CurveForm.density]
      rw [this]; exact hv.mul continuousOn_const
    exact hfp _ _ _ _ hG hA1 hcond.1 hcond.2 (fun ρ hρ => by simp only [CurveForm.density]; ring) hlc
  | phaseDerivativeMoment k =>
    unfold tailBallOfJet? at hB
    dsimp only at hB
    split_ifs at hB with hcond
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
    injection hB with hB; subst hB
    have hG : ContinuousOn (fun t => f.density x (ClosedFormDifferential.phaseDerivativeMoment k) l s t) Jr := by
      have : (fun t => f.density x (ClosedFormDifferential.phaseDerivativeMoment k) l s t) =
          fun t => l.point t ^ k * (s.value t * l.velocity) := by
        funext t; simp [CurveForm.density]
      rw [this]
      exact ((l.continuous_point.pow k).continuousOn).mul (hv.mul continuousOn_const)
    have hrep := represents_mul hS (represents_pow hS hzA k) hA1
    exact hfp _ _ _ _ hG hrep hcond.1 hcond.2 (fun ρ hρ => by simp only [CurveForm.density]; ring) hlc
  | phase =>
    unfold tailBallOfJet? at hB
    dsimp only at hB
    split_ifs at hB with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hord1, hordB⟩, hsimp⟩ := hcond
    injection hB with hB; subst hB
    obtain ⟨a1, ha1⟩ := hA1
    have hf0' : (FBall.neg f0).Contains S ((fun ρ => -s.phase (T ρ)) 1) := by
      simp only [hT1]; exact FBall.neg_sound hf0
    have hprim := primitiveOf_of_hasDeriv hS ha1 hord1 hΦc hΦd hf0'
    have hAΦ := represents_primitive hS hprim hord1
    have hrep := represents_neg (represents_mul hS hAΦ hzd)
    have hG : ContinuousOn (fun t => f.density x ClosedFormDifferential.phase l s t) Jr := by
      have : (fun t => f.density x ClosedFormDifferential.phase l s t) =
          fun t => s.phase t * l.velocity := by funext t; simp [CurveForm.density]
      rw [this]; exact hph.mul continuousOn_const
    exact hfp _ _ _ _ hG hrep hordB hsimp (fun ρ hρ => by simp only [CurveForm.density]; ring) hlc
  | logarithmicPhaseDerivative => exact absurd rfl hd

/-- Soundness of `tailLogOfJet?`: the finite part of `dF / F`, and the lower bound of `‖F‖` on the tail. -/
theorem tailLogOfJet_sound (hfp : TailFP S e T jac a cut Jr lcv) (he : 0 < e) {J : TailJet}
    (hA1 : J.A1.Represents S (fun ρ => s.value (T ρ) * (((jac ρ : ℝ) : ℂ) * l.velocity)))
    (hlc : J.lc.Contains S (Real.log lcv))
    (hv : ContinuousOn s.value Jr) (hph : ContinuousOn s.phase Jr)
    (hmem : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, T ρ ∈ Jr) (hsurj : ∀ t ∈ Jr, ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, T ρ = t)
    (hΦc : ContinuousOn (fun ρ => -s.phase (T ρ)) (Set.Ioc 0 1))
    (hΦd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => -s.phase (T ρ))
      (s.value (T ρ) * (((jac ρ : ℝ) : ℂ) * l.velocity)) ρ)
    (hT1 : T 1 = a) {f0 B : FBall} (hB : tailLogOfJet? S e J f0 = some B) (hf0 : f0.Contains S (s.phase a)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ),
      HasFinitePartE e (fun ε => ∫ t in a..cut ε,
        f.density x ClosedFormDifferential.logarithmicPhaseDerivative l s t) P r L ∧ B.Contains S L) ∧
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Jr, m ≤ ‖s.phase t‖ := by
  unfold tailLogOfJet? at hB
  obtain ⟨m, hm, hB⟩ := Option.bind_eq_some_iff.1 hB
  obtain ⟨AI, hAI, hB⟩ := Option.bind_eq_some_iff.1 hB
  dsimp only at hB
  split_ifs at hB with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨hord1, hi0⟩, hordB⟩, hsimp⟩ := hcond
  injection hB with hB; subst hB
  have hA1' := hA1
  obtain ⟨a1, ha1⟩ := hA1'
  have hf0' : (FBall.neg f0).Contains S ((fun ρ => -s.phase (T ρ)) 1) := by
    simp only [hT1]; exact FBall.neg_sound hf0
  have hprim := primitiveOf_of_hasDeriv hS ha1 hord1 hΦc hΦd hf0'
  have hAΦ := represents_primitive hS hprim hord1
  obtain ⟨hmpos, hlow⟩ := lowerBound?_sound hS hAΦ hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hlow' : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (m : ℝ) ≤ ‖-s.phase (T ρ)‖ := by
    intro ρ hρ
    have h := hlow ρ hρ
    have hk : (1 : ℝ) ≤ ρ ^ ((leadIdx (J.A1.primitive (J.A1.endConst S (FBall.neg f0))) : ℤ) -
        ((J.A1.primitive (J.A1.endConst S (FBall.neg f0))).q : ℤ)) :=
      one_le_zpow_of_nonpos' hρ.1 hρ.2 (by omega)
    nlinarith
  have hphase : ∀ t ∈ Jr, (m : ℝ) ≤ ‖s.phase t‖ := by
    intro t ht
    obtain ⟨ρ, hρ, hρt⟩ := hsurj t ht
    have := hlow' ρ hρ
    rw [hρt, norm_neg] at this
    exact this
  have hne : ∀ t ∈ Jr, s.phase t ≠ 0 := by
    intro t ht h0
    have := hphase t ht
    rw [h0, norm_zero] at this
    linarith
  have hAIr := represents_inv_of_check hS hAΦ hm hAI
  have hrep := represents_neg (represents_mul hS hA1 hAIr)
  have hG : ContinuousOn (fun t => f.density x ClosedFormDifferential.logarithmicPhaseDerivative l s t) Jr := by
    have : (fun t => f.density x ClosedFormDifferential.logarithmicPhaseDerivative l s t) =
        fun t => s.value t * l.velocity / s.phase t := by funext t; simp [CurveForm.density]
    rw [this]
    exact (hv.mul continuousOn_const).div hph hne
  refine ⟨?_, ⟨m, hm0, hphase⟩⟩
  refine hfp _ _ _ _ hG hrep hordB hsimp (fun ρ hρ => ?_) hlc
  have hne' : s.phase (T ρ) ≠ 0 := hne _ (hmem ρ hρ)
  simp only [CurveForm.density] at hne' ⊢
  push_cast
  rw [inv_neg]
  field_simp

end sound

end CatalanCore.Uniform.Decay.Machine
