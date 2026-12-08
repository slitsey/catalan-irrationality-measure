module

public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireJet
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireLog
public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurentInf
public import CatalanCore.Uniform.Decay.Machine.Eval.RayHandoff

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G1-wire, part E: the ray end of the last leg (jet lemmas)

At an end at infinity the leg parameter is `T = t₁ ρ^{-e}` (`ρ` the chart radius of the inverted chord end,
`t₁ = invT w₀ u₁` the hand-off). The functions of `ρ` `V = F'(T)`, `Φ = -F(T)` have `V' = -rayPull (F'' dz)`,
`Φ' = V · rayPull(velocity)`; the cut-off integral `∫_{t₁}^{1/ε} G` has the finite part given by `ray_cov`.
These are the ray analogues of `lift_V`, `lift_Φ`, `tail_fp_of_germ` (TailWireJet); the lift is the ordinary
`liftOf` of the ray, regular on its span `[0, ∞)`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

/-- The leg parameter at the chart radius `ρ` of a ray end: `T = t₁ ρ^{-e}`. -/
noncomputable def rayT (e : ℕ) (t₁ ρ : ℝ) : ℝ := t₁ * ρ ^ (-(e : ℤ))

theorem rayT_continuousOn (e : ℕ) (t₁ : ℝ) : ContinuousOn (rayT e t₁) (Set.Ioi 0) := by
  unfold rayT
  exact continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id _ fun x hx => Or.inl (ne_of_gt hx))

theorem hasDerivAt_rayT (e : ℕ) (t₁ ρ : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (rayT e t₁) (-((e : ℝ) * t₁ * ρ ^ (-(e : ℤ) - 1))) ρ := by
  have h := (hasDerivAt_zpow (-(e : ℤ)) ρ (Or.inl hρ)).const_mul t₁
  refine (h : HasDerivAt (fun y : ℝ => t₁ * y ^ (-(e : ℤ))) _ ρ).congr_deriv ?_
  push_cast; ring

theorem rayT_mem {e : ℕ} {t₁ : ℝ} (ht₁ : 0 < t₁) {ρ : ℝ} (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    rayT e t₁ ρ ∈ Set.Ici t₁ := by
  have h1 : ρ ^ e ≤ 1 := pow_le_one₀ hρ.1.le hρ.2
  have h2 : 0 < ρ ^ e := pow_pos hρ.1 e
  show t₁ ≤ t₁ * ρ ^ (-(e : ℤ))
  rw [zpow_neg, zpow_natCast]
  have : 1 ≤ (ρ ^ e)⁻¹ := one_le_inv_iff₀.mpr ⟨h2, h1⟩
  nlinarith

theorem rayT_mem_Ioi {e : ℕ} (he : 0 < e) {t₁ : ℝ} (ht₁ : 0 < t₁) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    rayT e t₁ ρ ∈ Set.Ioi t₁ := by
  have h1 : ρ ^ e < 1 := pow_lt_one₀ hρ.1.le hρ.2 he.ne'
  have h2 : 0 < ρ ^ e := pow_pos hρ.1 e
  show t₁ < t₁ * ρ ^ (-(e : ℤ))
  rw [zpow_neg, zpow_natCast]
  have : 1 < (ρ ^ e)⁻¹ := (one_lt_inv₀ h2).mpr h1
  nlinarith

section lift

/-- Pull a function `u` that is continuous on the window `[t₁, ∞)` with `u' = H` on `(t₁, ∞)` back along the ray
chart radius: continuous on `(0, 1]`, derivative `-(rayPull e t₁ H)` on `(0, 1)`. Only the window is read. -/
theorem comp_rayT {e : ℕ} (he : 0 < e) {t₁ : ℝ} (ht₁ : 0 < t₁) {u H : ℝ → ℂ}
    (huc : ContinuousOn u (Set.Ici t₁)) (hud : ∀ t ∈ Set.Ioi t₁, HasDerivAt u (H t) t) :
    ContinuousOn (fun ρ => u (rayT e t₁ ρ)) (Set.Ioc 0 1) ∧
    ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => u (rayT e t₁ ρ)) (-(rayPull e t₁ H ρ)) ρ := by
  refine ⟨huc.comp ((rayT_continuousOn e t₁).mono Set.Ioc_subset_Ioi_self)
    (fun ρ hρ => rayT_mem ht₁ hρ), fun ρ hρ => ?_⟩
  have h1 := hud _ (rayT_mem_Ioi he ht₁ hρ)
  have h2 := h1.scomp ρ (hasDerivAt_rayT e t₁ ρ hρ.1.ne')
  refine h2.congr_deriv ?_
  simp only [rayPull, rayT, Complex.real_smul]
  push_cast; ring

/-- `F'` along the ray chart radius, for an abstract lift read on the window `[t₁, ∞)` only. -/
theorem lift_V_ray {e : ℕ} (he : 0 < e) {t₁ : ℝ} (ht₁ : 0 < t₁) (s : SheetLift) {G : ℝ → ℂ}
    (hvc : ContinuousOn s.value (Set.Ici t₁)) (hvd : ∀ t ∈ Set.Ioi t₁, HasDerivAt s.value (G t) t) :
    ContinuousOn (fun ρ => s.value (rayT e t₁ ρ)) (Set.Ioc 0 1) ∧
    ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => s.value (rayT e t₁ ρ)) (-(rayPull e t₁ G ρ)) ρ :=
  comp_rayT he ht₁ hvc hvd

/-- `Φ = -F` along the ray chart radius, window version. -/
theorem lift_Φ_ray {e : ℕ} (he : 0 < e) {t₁ : ℝ} (ht₁ : 0 < t₁) (s : SheetLift) (v : ℂ)
    (hphc : ContinuousOn s.phase (Set.Ici t₁))
    (hphd : ∀ t ∈ Set.Ioi t₁, HasDerivAt s.phase (s.value t * v) t) :
    ContinuousOn (fun ρ => -s.phase (rayT e t₁ ρ)) (Set.Ioc 0 1) ∧
    ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => -s.phase (rayT e t₁ ρ))
      (s.value (rayT e t₁ ρ) * rayPull e t₁ (fun _ => v) ρ) ρ := by
  obtain ⟨hc, hd⟩ := comp_rayT he ht₁ hphc hphd
  refine ⟨hc.neg, fun ρ hρ => ?_⟩
  refine (hd ρ hρ).neg.congr_deriv ?_
  simp only [rayPull, rayT, Complex.real_smul]
  push_cast; ring

end lift

theorem tail_fp_of_germ_ray {S : ℕ} (hS : 0 < S) {e : ℕ} (he : 0 < e) {t₁ : ℝ} (ht₁ : 0 < t₁)
    {G : ℝ → ℂ} (hG : ContinuousOn G (Set.Ici t₁)) {B : LogLaurent} {h : ℝ → ℂ}
    (hB : B.Represents S h) (hord : 0 ≤ B.ord) (hsimp : B.logFreeCheck = true)
    (hpull : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, rayPull e t₁ G ρ = h ρ) {lc : FBall}
    (hlc : lc.Contains S (Real.log (1 / t₁))) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE e (fun ε => ∫ t in t₁..(1 / ε), G t) P r L ∧
      (B.finitePartBall S e lc).Contains S L := by
  refine finitePart_of_represents_simple hS hB hord he (one_div_pos.mpr ht₁) hlc ?_ hsimp
  intro ε hε0 hεc
  show (∫ t in t₁..(1 / ε), G t) = _
  rw [ray_cov he ht₁ hG hε0 hεc]
  obtain ⟨r0, r1, -⟩ := cutRadius he (div_pos hε0 (one_div_pos.mpr ht₁)) ((div_lt_one (one_div_pos.mpr ht₁)).mpr hεc)
  refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
  rw [Set.uIcc_of_le r1.le] at hρ
  exact hpull ρ ⟨lt_of_lt_of_le r0 hρ.1, hρ.2⟩

/-- The last leg of a ray end: the cut-off integral over `[0, ε⁻¹]` splits at the hand-off `T₀`. -/
theorem lastFP_ray {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (p : Leg × SheetLift)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hray : p.1.shape = LegShape.ray)
    (hcont : ContinuousOn (fun t => f.density x d p.1 p.2 t) (Set.Ici 0))
    {e : ℕ} (he : 0 < e) {P : Polynomial ℂ} {r L : ℂ}
    (hFP : HasFinitePartE e (fun ε => ∫ t in T₀..(1 / ε), f.density x d p.1 p.2 t) P r L) :
    legFP f x d p = L + ∫ t in (0 : ℝ)..T₀, f.density x d p.1 p.2 t := by
  set C : ℂ := ∫ t in (0 : ℝ)..T₀, f.density x d p.1 p.2 t with hC
  have hint : IntervalIntegrable (fun t => f.density x d p.1 p.2 t) volume 0 T₀ :=
    ContinuousOn.intervalIntegrable (hcont.mono (by
      rw [Set.uIcc_of_le hT₀.le]; exact fun t ht => ht.1))
  have hsplit := period_ray_split hT₀ (hcont.mono fun t ht => le_trans hT₀.le ht) hint
  have hfp : legFP f x d p = finitePart (fun ε : ℝ => ∫ t in Set.Icc (0 : ℝ) ε⁻¹, f.density x d p.1 p.2 t) := by
    unfold legFP
    congr 1
    funext ε
    simp only [hray]
  rw [hfp]
  have h2 : HasFinitePartE e (fun ε : ℝ => ∫ t in Set.Icc (0 : ℝ) ε⁻¹, f.density x d p.1 p.2 t) P r (L + C) := by
    refine ⟨hFP.1, ?_⟩
    have h1 := hFP.2.add_const C
    refine h1.congr' ?_
    filter_upwards [hsplit] with ε hε
    rw [hε]
    ring
  rw [finitePart_eqE he h2]

/-! ### The jet of a ray end: pole germs, the context, the computed jet -/

theorem rayT_one (e : ℕ) (t₁ : ℝ) : rayT e t₁ 1 = t₁ := by simp [rayT]

/-- The lift's value and phase are continuous on the span `[0, ∞)` of a ray. -/
theorem lift_continuous_span {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {yg : ℝ → ℂ} (c1 c0 : ℂ)
    (hyc : ContinuousOn yg l.span)
    (hden : ∀ t ∈ l.span, f.secondDerivative.den.eval x (l.point t) (yg t) ≠ 0) :
    ContinuousOn (liftOf f x l yg c1 c0).value l.span ∧ ContinuousOn (liftOf f x l yg c1 c0).phase l.span := by
  have hg := legG_continuousOn f x l hyc hden
  have hv := prim0_continuousOn_span l hg c1
  exact ⟨hv, prim0_continuousOn_span l (hv.mul continuousOn_const) c0⟩

/-- a polynomial in `ρ` with a pole of order `q`: `Σ b_i ρ^{i - q}` -/
def rayPoleGerm (q K : ℕ) (coef : ℕ → FBall) : LogLaurent :=
  ⟨q, [⟨(List.range K).map coef⟩], (K : ℤ), 0⟩

theorem represents_rayPoleGerm {S q K : ℕ} {coef : ℕ → FBall} {b : ℕ → ℂ}
    (hb : ∀ i < K, (coef i).Contains S (b i)) :
    (rayPoleGerm q K coef).Represents S
      (fun ρ : ℝ => ∑ i ∈ Finset.range K, b i * (ρ : ℂ) ^ ((i : ℤ) - (q : ℤ))) := by
  refine ⟨fun l i => b i, ?_, by simp [rayPoleGerm], ?_, ?_⟩
  · intro l j hj
    have hl : l = 0 := by
      by_contra h
      have h1 : (rayPoleGerm q K coef).coeffs.length ≤ l := by simp [rayPoleGerm]; omega
      rw [LogLaurent.len_ser_of_ge h1] at hj; omega
    subst hl
    have hj' : j < K := by simpa [rayPoleGerm, LogLaurent.ser, BSeries.len] using hj
    have hget : ((rayPoleGerm q K coef).ser 0).get j = coef j := by
      simp [rayPoleGerm, LogLaurent.ser, BSeries.get, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range, hj']
    show (((rayPoleGerm q K coef).ser 0).get j).Contains S (b j)
    rw [hget]; exact hb j hj'
  · refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    intro ρ hρ
    have hne : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
    exact (Complex.continuous_ofReal.continuousAt.zpow₀ _ (Or.inl hne)).continuousWithinAt
  · intro ρ _
    simp [LogLaurent.evalAt, rayPoleGerm, LogLaurent.ser, BSeries.len]

/-- `zρ = rayPull (const v) = e t₁ v ρ^{-(e+1)}` -/
def rayZdGerm (e K : ℕ) (cvE : FBall) : LogLaurent :=
  rayPoleGerm (e + 1) K fun i => if i = 0 then cvE else FBall.zero

theorem represents_rayZd {S e K : ℕ} (hK : 0 < K) {cvE : FBall} {w : ℂ} (hw : cvE.Contains S w) :
    (rayZdGerm e K cvE).Represents S (fun ρ : ℝ => w * (ρ : ℂ) ^ (-((e : ℤ) + 1))) := by
  have h := represents_rayPoleGerm (S := S) (q := e + 1) (K := K)
    (coef := fun i => if i = 0 then cvE else FBall.zero) (b := fun i => if i = 0 then w else 0)
    (fun i hi => by
      by_cases h0 : i = 0
      · simp [h0, hw]
      · simp [h0, FBall.zero_sound S])
  have hfun : (fun ρ : ℝ => ∑ i ∈ Finset.range K, (if i = 0 then w else 0) * (ρ : ℂ) ^ ((i : ℤ) - ((e + 1 : ℕ) : ℤ))) =
      fun ρ : ℝ => w * (ρ : ℂ) ^ (-((e : ℤ) + 1)) := by
    funext ρ
    rw [Finset.sum_eq_single 0]
    · have : ((0 : ℕ) : ℤ) - ((e + 1 : ℕ) : ℤ) = -((e : ℤ) + 1) := by push_cast; ring
      simp [this]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.2 hK) h
  rw [hfun] at h
  exact h

/-- `z(t(ρ)) = z(0) + t₁ d ρ^{-e}` -/
def rayZaGerm (e K : ℕ) (cp pt : FBall) : LogLaurent :=
  rayPoleGerm e K fun i => if i = 0 then cp else if i = e then pt else FBall.zero

theorem represents_rayZa {S e K : ℕ} (he : 0 < e) (hK : e < K) {cp pt : FBall} {w p : ℂ}
    (hw : cp.Contains S w) (hp : pt.Contains S p) :
    (rayZaGerm e K cp pt).Represents S (fun ρ : ℝ => w * (ρ : ℂ) ^ (-(e : ℤ)) + p) := by
  have h := represents_rayPoleGerm (S := S) (q := e) (K := K)
    (coef := fun i => if i = 0 then cp else if i = e then pt else FBall.zero)
    (b := fun i => if i = 0 then w else if i = e then p else 0)
    (fun i hi => by
      by_cases h0 : i = 0
      · simp [h0, hw]
      · by_cases h1 : i = e
        · have he0 : e ≠ 0 := he.ne'
          simp [h0, h1, he0, hp]
        · simp [h0, h1, FBall.zero_sound S])
  have hfun : (fun ρ : ℝ => ∑ i ∈ Finset.range K,
      (if i = 0 then w else if i = e then p else 0) * (ρ : ℂ) ^ ((i : ℤ) - (e : ℤ))) =
      fun ρ : ℝ => w * (ρ : ℂ) ^ (-(e : ℤ)) + p := by
    funext ρ
    rw [Finset.sum_eq_add 0 e he.ne]
    · simp [he.ne', zpow_zero]
    · intro i _ hi; simp [hi.1, hi.2]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro h; exact absurd (Finset.mem_range.2 hK) h
  rw [hfun] at h
  exact h

theorem rayPull_const_eq (e : ℕ) (t₁ : ℝ) (v : ℂ) :
    rayPull e t₁ (fun _ => v) = fun ρ : ℝ => ((e : ℂ) * (t₁ : ℂ) * v) * (ρ : ℂ) ^ (-((e : ℤ) + 1)) := by
  funext ρ
  simp only [rayPull]
  rw [show -(e : ℤ) - 1 = -((e : ℤ) + 1) by ring]
  push_cast
  ring

/-- the computed jet of a ray end, on the inverted chart `ch` (a finite chord chart of `f.rayInverted`) with
the inverted tail piece `tailI` of the hand-off at `T₁ = tail.t₁`. -/
def tailJetRay? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (tail tailI : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n) (f1 : FBall) :
    Option TailJet :=
  (ch.integrandGerm? S st (f.rayInverted l.start l.finish ch.κ) xs tailI zr tauS cert).bind fun A0 =>
    let tb := FBall.ofFrac S tail.t₁.num tail.t₁.den
    let cp := FBall.mul S tb (l.velocityBall S xs)
    let ib := FBall.ofFrac S (1 / tail.t₁).num (1 / tail.t₁).den
    (FBall.log? S st.newtonIters st.taylorTerms ib).bind fun lc =>
      TailJet.mk? S ch.e A0 f1 (fun K => rayZdGerm ch.e K (FBall.mulInt (ch.e : Int) cp))
        (fun K => rayZaGerm ch.e K cp (l.pointBall S xs 0)) lc

/-- The finite-part ball of the tail of a ray, of every differential. -/
def tailBallRay? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n)
    (d : ClosedFormDifferential) (f1 f0 : FBall) : Option FBall :=
  (rayHand S xs ch.κ tail).bind fun tailI =>
    (tailJetRay? S st f xs l ch tail tailI zr tauS cert f1).bind fun J => tailBallOfJetAll? S ch.e J d f0

/-- The facts of a ray-ended lift that the tail contribution reads (`yg` the glued root on `[0, ∞)`). -/
structure RayCtx {n : ℕ} (S : ℕ) (f : CurveForm n) (x : Fin n → ℝ) (l : LegSpec n) (tail : TubePiece)
    (yg : ℝ → ℂ) : Prop where
  hsh : l.shape = LegShape.ray
  h0 : (0 : ℝ) < tail.t₀
  ht01 : (tail.t₀ : ℝ) < tail.t₁
  hyc : ContinuousOn yg (Set.Ici 0)
  hden : ∀ t ∈ Set.Ici (0 : ℝ), f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0
  hroot : ∀ t ∈ Set.Ici (0 : ℝ), f.poly.eval x ((l.at x).point t) (yg t) = 0
  hPy : ∀ t ∈ Set.Ici (0 : ℝ), (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0
  hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (yg t)
/-- The window facts of an ABSTRACT lift `s` at an end at infinity: the root and its simplicity on `(t₀, ∞)`, the
tube disc on `(t₀, t₁)`, and the two derivative relations of `value` and `phase` on `[t₁, ∞)`. Nothing is asked of
`s` on `[0, t₀]`. -/
structure RayWin {n : ℕ} (S : ℕ) (f : CurveForm n) (x : Fin n → ℝ) (l : LegSpec n) (tail : TubePiece)
    (s : SheetLift) : Prop where
  hsh : l.shape = LegShape.ray
  h0 : (0 : ℝ) < tail.t₀
  ht01 : (tail.t₀ : ℝ) < tail.t₁
  hyc : ContinuousOn s.y (Set.Ioi (tail.t₀ : ℝ))
  hroot : ∀ t ∈ Set.Ioi (tail.t₀ : ℝ), f.poly.eval x ((l.at x).point t) (s.y t) = 0
  hPy : ∀ t ∈ Set.Ioi (tail.t₀ : ℝ), (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0
  hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)
  hvc : ContinuousOn s.value (Set.Ici (tail.t₁ : ℝ))
  hphc : ContinuousOn s.phase (Set.Ici (tail.t₁ : ℝ))
  hvd : ∀ t ∈ Set.Ioi (tail.t₁ : ℝ),
    HasDerivAt s.value (f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) t
  hphd : ∀ t ∈ Set.Ioi (tail.t₁ : ℝ), HasDerivAt s.phase (s.value t * (l.at x).velocity) t

/-- The anchored lift `liftOf` of a `RayCtx` satisfies the window facts. -/
theorem RayCtx.win {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n} {tail : TubePiece}
    {yg : ℝ → ℂ} (ctx : RayCtx S f x l tail yg) (c1 c0 : ℂ) :
    RayWin S f x l tail (liftOf f x (l.at x) yg c1 c0) := by
  have hray : (l.at x).shape = LegShape.ray := ctx.hsh
  have hspan : (l.at x).span = Set.Ici 0 := Leg.span_of_ray hray
  have hyc' : ContinuousOn yg (l.at x).span := by rw [hspan]; exact ctx.hyc
  have hden' : ∀ t ∈ (l.at x).span, f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0 := by
    rw [hspan]; exact ctx.hden
  have hg := legG_continuousOn f x (l.at x) hyc' hden'
  obtain ⟨hv, hph⟩ := lift_continuous_span f x (l.at x) c1 c0 hyc' hden'
  have hg2 : ContinuousOn (fun t => (liftOf f x (l.at x) yg c1 c0).value t * (l.at x).velocity) (l.at x).span :=
    hv.mul continuousOn_const
  have ht1pos : (0 : ℝ) < tail.t₁ := lt_trans ctx.h0 ctx.ht01
  have hmI : ∀ t : ℝ, (tail.t₁ : ℝ) ≤ t → (0 : ℝ) ≤ t := fun t ht => le_trans ht1pos.le ht
  have hT : ∀ t ∈ Set.Ioi (tail.t₁ : ℝ), t ∈ (l.at x).interior := fun t ht => by
    simp only [Leg.interior, hray]
    exact lt_trans ht1pos ht
  have hmO : Set.Ioi (tail.t₀ : ℝ) ⊆ Set.Ici (0 : ℝ) := fun t ht => le_of_lt (lt_trans ctx.h0 ht)
  refine ⟨ctx.hsh, ctx.h0, ctx.ht01, ctx.hyc.mono hmO, fun t ht => ctx.hroot t (hmO ht),
    fun t ht => ctx.hPy t (hmO ht), ctx.hdisc, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine hv.mono ?_
    rw [hspan]; exact fun t ht => hmI t ht
  · refine hph.mono ?_
    rw [hspan]; exact fun t ht => hmI t ht
  · exact prim0_hasDerivAt_of hg (Leg.span_nonneg (Leg.interior_subset_span _ (hT t ht)))
      (Leg.span_nhds (hT t ht)).1 (Leg.span_nhds (hT t ht)).2 c1
  · exact prim0_hasDerivAt_of hg2 (Leg.span_nonneg (Leg.interior_subset_span _ (hT t ht)))
      (Leg.span_nhds (hT t ht)).1 (Leg.span_nhds (hT t ht)).2 c0

/-- The family form of `RayCtx.win`. -/
theorem RayCtx.win_family {n S : ℕ} {f : CurveForm n} {l : LegSpec n} {tail : TubePiece}
    (b : CertifiedParameters n) (s : (Fin n → ℝ) → SheetLift) {f1 f0 : FBall}
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), RayCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → RayWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁) := by
  intro x hx
  obtain ⟨yg, c1, c0, ctx, hs, hf1, hf0⟩ := hlift x hx
  rw [hs] at hf1 hf0 ⊢
  exact ⟨ctx.win c1 c0, hf1, hf0⟩


/-- the ray end as a reparametrisation of the tail -/
theorem tailFP_ray {S : ℕ} (hS : 0 < S) {e : ℕ} (he : 0 < e) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    TailFP S e (rayT e t₁) (fun ρ => e * t₁ * ρ ^ (-(e : ℤ) - 1)) t₁ (fun ε => 1 / ε) (Set.Ici t₁) (1 / t₁) := by
  intro G B h lc hG hB hord hsimp hpull hlc
  exact tail_fp_of_germ_ray hS he ht₁ hG hB hord hsimp hpull hlc

theorem tailBallRay?_eq {n S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    {d : ClosedFormDifferential} {f1 f0 B : FBall}
    (hB : tailBallRay? S st f xs l ch tail zr tauS cert d f1 f0 = some B) :
    ∃ tailI J, rayHand S xs ch.κ tail = some tailI ∧ tailJetRay? S st f xs l ch tail tailI zr tauS cert f1 = some J ∧
      tailBallOfJetAll? S ch.e J d f0 = some B := by
  unfold tailBallRay? at hB
  obtain ⟨tailI, h1, h2⟩ := Option.bind_eq_some_iff.1 hB
  obtain ⟨J, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  exact ⟨tailI, J, h1, h3, h4⟩

/-- The chart jet of a ray tail for an ABSTRACT lift `s`, read on the tail window `[t₁, ∞)` only (`RayWin`): the
anchor is `f1 ∋ s.value t₁`. `tailJetRay_sound` is the corollary with `s = liftOf …`. -/
theorem tailJetRay_sound_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail tailI : TubePiece)
    (zr tauS : FBall) (ch : EndChart n)
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    {s : SheetLift} (hw : RayWin S f x l tail s) {f1 : FBall} {J : TailJet}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hf1 : f1.Contains S (s.value tail.t₁)) :
    0 ≤ J.A2.ord ∧ 0 < ch.e ∧
    J.AV.Represents S (fun ρ => s.value (rayT ch.e (tail.t₁ : ℝ) ρ)) ∧
    J.zd.Represents S (rayPull ch.e (tail.t₁ : ℝ) (fun _ => (l.at x).velocity)) ∧
    J.zA.Represents S (fun ρ => (l.at x).point (rayT ch.e (tail.t₁ : ℝ) ρ)) ∧
    J.A1.Represents S (fun ρ => s.value (rayT ch.e (tail.t₁ : ℝ) ρ) *
      rayPull ch.e (tail.t₁ : ℝ) (fun _ => (l.at x).velocity) ρ) ∧
    J.lc.Contains S (Real.log (1 / (tail.t₁ : ℝ))) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨h0q, h01q, hI0, hI1⟩ := rayHand_spec hh
  unfold tailJetRay? at hJ
  obtain ⟨A0, hA0, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  dsimp only at hJ
  obtain ⟨lc, hlc, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  have he := TailJet.mk?_e_pos hJ
  set t1 : ℝ := (tail.t₁ : ℝ) with ht1def
  have ht1q : 0 < tail.t₁ := lt_trans h0q h01q
  have ht1pos : 0 < t1 := by rw [ht1def]; exact_mod_cast ht1q
  obtain ⟨hVc, hVd⟩ := lift_V_ray he ht1pos s (G := fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) *
    (l.at x).velocity) hw.hvc hw.hvd
  -- the germ of the inverted chart
  have hw₀ : (0 : ℚ) < 1 / tail.t₀ := one_div_pos.2 h0q
  have hu0 : (0 : ℝ) < 1 - ((tail.t₀ / tail.t₁ : ℚ) : ℝ) := by
    have : (tail.t₀ / tail.t₁ : ℚ) < 1 := (div_lt_one ht1q).2 h01q
    have : ((tail.t₀ / tail.t₁ : ℚ) : ℝ) < 1 := by exact_mod_cast this
    linarith
  have hu1 : (0 : ℝ) < ((tail.t₀ / tail.t₁ : ℚ) : ℝ) := by exact_mod_cast div_pos h0q ht1q
  have ht01I : (tailI.t₀ : ℝ) < tailI.t₁ := by
    rw [hI0, hI1]; push_cast at hu0 ⊢; linarith
  have ht1I : (tailI.t₁ : ℝ) < 1 := by
    rw [hI1]; push_cast at hu1 ⊢; linarith
  have hsc : ContinuousOn s.y (Set.Ioi (invT (1 / tail.t₀) (tailI.t₀ : ℝ))) := by
    rw [hI0, Rat.cast_zero, invT_zero' h0q]
    exact hw.hyc
  have hs' : ∀ T : ℝ, invT (1 / tail.t₀) (tailI.t₀ : ℝ) < T →
      f.poly.eval x (cpt x l.start + cpt x l.finish * (T : ℂ)) (s.y T) = 0 ∧
      (f.poly.pder .y).eval x (cpt x l.start + cpt x l.finish * (T : ℂ)) (s.y T) ≠ 0 := by
    intro T hT
    rw [hI0, Rat.cast_zero, invT_zero' h0q] at hT
    rw [← LegSpec.at_point_ray l x hw.hsh T]
    exact ⟨hw.hroot T hT, hw.hPy T hT⟩
  have hdisc : ∀ u ∈ Set.Ioo (tailI.t₀ : ℝ) tailI.t₁,
      tailI.disc.Contains S (s.y (invT (1 / tail.t₀) u) * ((invW (1 / tail.t₀) u : ℝ) : ℂ) ^ ch.κ) := by
    rw [hI0, Rat.cast_zero]
    exact rayHand_sound hS hxs hh hw.hdisc
  have hrep := ray_germ_represents f l.start l.finish ch.κ hS st b cert hx hw₀ tailI zr tauS ch htd hA0 ht01I
    ht1I htube s hsc hs' hdisc
  have hinvT : invT (1 / tail.t₀) (tailI.t₁ : ℝ) = t1 := by
    rw [hI1]; exact invT_handoff h0q ht1q
  rw [hinvT] at hrep
  have hg0 : (fun t : ℝ => f.secondDerivative.value x (cpt x l.start + cpt x l.finish * (t : ℂ)) (s.y t) *
      cpt x l.finish) = fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity := by
    funext t
    rw [LegSpec.at_point_ray l x hw.hsh, LegSpec.at_velocity_ray l x hw.hsh]
  rw [hg0] at hrep
  have hf1V : f1.Contains S (s.value (rayT ch.e t1 1)) := by rw [rayT_one]; exact hf1
  -- the polynomial germs
  have hvel := l.velocityBall_sound hS hxs
  have htb := ofFrac_rat_sound hS tail.t₁
  have hcp := FBall.mul_sound hS htb hvel
  have hcpe := FBall.mulInt_sound (ch.e : Int) hcp
  have hp0 := l.pointBall_sound hS hxs 0
  have hzdK : ∀ K, ch.e + 1 ≤ K → (rayZdGerm ch.e K (FBall.mulInt (ch.e : Int)
      (FBall.mul S (FBall.ofFrac S tail.t₁.num tail.t₁.den) (l.velocityBall S (b.toBalls S))))).Represents S
      (rayPull ch.e t1 (fun _ => (l.at x).velocity)) := by
    intro K hK
    have h := represents_rayZd (S := S) (e := ch.e) (K := K) (by omega) hcpe
    have hfun : (fun ρ : ℝ => (((ch.e : Int) : ℂ) * (((tail.t₁ : ℚ) : ℂ) * (l.at x).velocity)) *
        (ρ : ℂ) ^ (-((ch.e : ℤ) + 1))) = rayPull ch.e t1 (fun _ => (l.at x).velocity) := by
      rw [rayPull_const_eq]
      funext ρ
      simp only [ht1def]
      push_cast
      ring
    rwa [hfun] at h
  have hzAK : ∀ K, ch.e + 1 ≤ K → (rayZaGerm ch.e K
      (FBall.mul S (FBall.ofFrac S tail.t₁.num tail.t₁.den) (l.velocityBall S (b.toBalls S)))
      (l.pointBall S (b.toBalls S) 0)).Represents S (fun ρ => (l.at x).point (rayT ch.e t1 ρ)) := by
    intro K hK
    have h := represents_rayZa (S := S) (e := ch.e) (K := K) he (by omega) hcp hp0
    have hfun : (fun ρ : ℝ => (((tail.t₁ : ℚ) : ℂ) * (l.at x).velocity) * (ρ : ℂ) ^ (-(ch.e : ℤ)) +
        (l.at x).point (((0 : ℚ) : ℝ))) = fun ρ => (l.at x).point (rayT ch.e t1 ρ) := by
      funext ρ
      rw [Leg.point_eq (l.at x) (((0 : ℚ) : ℝ)), Leg.point_eq (l.at x) (rayT ch.e t1 ρ)]
      simp only [rayT, ht1def]
      push_cast
      ring
    rwa [hfun] at h
  have hcore := TailJet.mk?_sound hS hJ hrep hVc hVd hf1V (zρ := rayPull ch.e t1 (fun _ => (l.at x).velocity))
    (zf := fun ρ => (l.at x).point (rayT ch.e t1 ρ)) hzdK hzAK
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcore
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  rw [h7]
  have hib := ofFrac_rat_sound hS (1 / tail.t₁)
  have e1 : (((1 / tail.t₁ : ℚ)) : ℂ) = (((1 / t1 : ℝ)) : ℂ) := by
    simp only [ht1def]; push_cast; ring
  rw [e1] at hib
  have := FBall.log?_sound hS hib hlc
  have e2 : Complex.log ((1 / t1 : ℝ) : ℂ) = ((Real.log (1 / t1) : ℝ) : ℂ) :=
    (Complex.ofReal_log (one_div_pos.2 ht1pos).le).symm
  rw [e2] at this
  exact this.2

/-- The anchored form of `tailJetRay_sound_win`: `RayCtx` on all of `[0, ∞)`, the lift `liftOf` anchored at `0`. -/
theorem tailJetRay_sound {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail tailI : TubePiece)
    (zr tauS : FBall) (ch : EndChart n)
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    {yg : ℝ → ℂ} (c1 c0 : ℂ) (ctx : RayCtx S f x l tail yg) {f1 : FBall} {J : TailJet}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hf1 : f1.Contains S ((liftOf f x (l.at x) yg c1 c0).value tail.t₁)) :
    0 ≤ J.A2.ord ∧ 0 < ch.e ∧
    J.AV.Represents S (fun ρ => (liftOf f x (l.at x) yg c1 c0).value (rayT ch.e (tail.t₁ : ℝ) ρ)) ∧
    J.zd.Represents S (rayPull ch.e (tail.t₁ : ℝ) (fun _ => (l.at x).velocity)) ∧
    J.zA.Represents S (fun ρ => (l.at x).point (rayT ch.e (tail.t₁ : ℝ) ρ)) ∧
    J.A1.Represents S (fun ρ => (liftOf f x (l.at x) yg c1 c0).value (rayT ch.e (tail.t₁ : ℝ) ρ) *
      rayPull ch.e (tail.t₁ : ℝ) (fun _ => (l.at x).velocity) ρ) ∧
    J.lc.Contains S (Real.log (1 / (tail.t₁ : ℝ))) :=
  tailJetRay_sound_win hS f st b cert hx l tail tailI zr tauS ch hh htd htube (ctx.win c1 c0) hJ hf1

/-- The tail contribution of every differential at an end at infinity, for an ABSTRACT lift `s` read on the tail
window `[t₁, ∞)` only. -/
theorem tailBallRay?_sound_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail tailI : TubePiece)
    (zr tauS : FBall) (ch : EndChart n)
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    {s : SheetLift} (hw : RayWin S f x l tail s) (d : ClosedFormDifferential)
    {f1 f0 : FBall} {J : TailJet} {B : FBall}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hBJ : tailBallOfJetAll? S ch.e J d f0 = some B)
    (hf1 : f1.Contains S (s.value tail.t₁))
    (hf0 : f0.Contains S (s.phase tail.t₁)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
        (fun ε => ∫ t in (tail.t₁ : ℝ)..(1 / ε), f.density x d (l.at x) s t)
        P r L ∧ B.Contains S L) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Ici (tail.t₁ : ℝ), m ≤ ‖s.phase t‖) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨h0q, h01q, hI0, hI1⟩ := rayHand_spec hh
  obtain ⟨hord2, he, hAV, hzd, hzA, hA1, hlc⟩ :=
    tailJetRay_sound_win hS f st b cert hx l tail tailI zr tauS ch hh htd htube hw hJ hf1
  set t1 : ℝ := (tail.t₁ : ℝ) with ht1def
  have ht1pos : 0 < t1 := by
    have ht1q : 0 < tail.t₁ := lt_trans h0q h01q
    rw [ht1def]; exact_mod_cast ht1q
  obtain ⟨hΦc, hΦd⟩ := lift_Φ_ray he ht1pos s (l.at x).velocity hw.hphc hw.hphd
  have hfp := tailFP_ray hS he ht1pos
  have hmem : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, rayT ch.e t1 ρ ∈ Set.Ici t1 := fun ρ hρ => rayT_mem ht1pos hρ
  have hsurj : ∀ t ∈ Set.Ici t1, ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, rayT ch.e t1 ρ = t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ht1pos ht
    have hx0 : 0 < t1 / t := div_pos ht1pos ht0
    have hx1 : t1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht
    obtain ⟨ρ, hρ, hρe⟩ := exists_radius he hx0 hx1
    refine ⟨ρ, hρ, ?_⟩
    unfold rayT
    rw [zpow_neg, zpow_natCast, hρe]
    field_simp
  cases d with
  | logarithmicPhaseDerivative =>
    have hBJ' : tailLogOfJet? S ch.e J f0 = some B := hBJ
    have := tailLogOfJet_sound hS f x (l.at x) s (rayT ch.e t1) (fun ρ => ch.e * t1 * ρ ^ (-(ch.e : ℤ) - 1)) t1
      (fun ε => 1 / ε) (Set.Ici t1) (1 / t1) hfp he hA1 hlc hw.hvc hw.hphc hmem hsurj hΦc hΦd
      (rayT_one ch.e t1) hBJ' hf0
    exact ⟨this.1, fun _ => this.2⟩
  | phase =>
    have hBJ' : tailBallOfJet? S ch.e J ClosedFormDifferential.phase f0 = some B := hBJ
    exact ⟨tailBallOfJet_sound hS f x (l.at x) s (rayT ch.e t1) (fun ρ => ch.e * t1 * ρ ^ (-(ch.e : ℤ) - 1)) t1
      (fun ε => 1 / ε) (Set.Ici t1) (1 / t1) hfp hzd hzA hA1 hlc hw.hvc hw.hphc hΦc hΦd
      (rayT_one ch.e t1) _ hBJ' hf0 (by simp), fun h => absurd h (by simp)⟩
  | phaseDerivative =>
    have hBJ' : tailBallOfJet? S ch.e J ClosedFormDifferential.phaseDerivative f0 = some B := hBJ
    exact ⟨tailBallOfJet_sound hS f x (l.at x) s (rayT ch.e t1) (fun ρ => ch.e * t1 * ρ ^ (-(ch.e : ℤ) - 1)) t1
      (fun ε => 1 / ε) (Set.Ici t1) (1 / t1) hfp hzd hzA hA1 hlc hw.hvc hw.hphc hΦc hΦd
      (rayT_one ch.e t1) _ hBJ' hf0 (by simp), fun h => absurd h (by simp)⟩
  | phaseDerivativeMoment k =>
    have hBJ' : tailBallOfJet? S ch.e J (ClosedFormDifferential.phaseDerivativeMoment k) f0 = some B := hBJ
    exact ⟨tailBallOfJet_sound hS f x (l.at x) s (rayT ch.e t1) (fun ρ => ch.e * t1 * ρ ^ (-(ch.e : ℤ) - 1)) t1
      (fun ε => 1 / ε) (Set.Ici t1) (1 / t1) hfp hzd hzA hA1 hlc hw.hvc hw.hphc hΦc hΦd
      (rayT_one ch.e t1) _ hBJ' hf0 (by simp), fun h => absurd h (by simp)⟩



/-- The anchored form of `tailBallRay?_sound_win`. -/
theorem tailBallRay?_sound {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail tailI : TubePiece)
    (zr tauS : FBall) (ch : EndChart n)
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    {yg : ℝ → ℂ} (c1 c0 : ℂ) (ctx : RayCtx S f x l tail yg) (d : ClosedFormDifferential)
    {f1 f0 : FBall} {J : TailJet} {B : FBall}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hBJ : tailBallOfJetAll? S ch.e J d f0 = some B)
    (hf1 : f1.Contains S ((liftOf f x (l.at x) yg c1 c0).value tail.t₁))
    (hf0 : f0.Contains S ((liftOf f x (l.at x) yg c1 c0).phase tail.t₁)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
        (fun ε => ∫ t in (tail.t₁ : ℝ)..(1 / ε), f.density x d (l.at x) (liftOf f x (l.at x) yg c1 c0) t)
        P r L ∧ B.Contains S L) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Ici (tail.t₁ : ℝ), m ≤ ‖(liftOf f x (l.at x) yg c1 c0).phase t‖) :=
  tailBallRay?_sound_win hS f st b cert hx l tail tailI zr tauS ch hh htd htube (ctx.win c1 c0) d hJ hBJ hf1 hf0

/-- The tail ball of the last leg of a route: ray end or chord end. -/
def tailBallAny? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n)
    (d : ClosedFormDifferential) (f1 f0 : FBall) : Option FBall :=
  match l.shape with
  | .ray => tailBallRay? S st f xs l ch tail zr tauS cert d f1 f0
  | _ => tailBall? S st f xs l ch tail zr tauS cert d f1 f0

theorem tailBallAny?_ray {n : ℕ} {S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    {d : ClosedFormDifferential} {f1 f0 : FBall} (h : l.shape = LegShape.ray) :
    tailBallAny? S st f xs l ch tail zr tauS cert d f1 f0 = tailBallRay? S st f xs l ch tail zr tauS cert d f1 f0 := by
  unfold tailBallAny?
  rw [h]

theorem tailBallAny?_chord {n : ℕ} {S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    {d : ClosedFormDifferential} {f1 f0 : FBall} (h : l.shape ≠ LegShape.ray) :
    tailBallAny? S st f xs l ch tail zr tauS cert d f1 f0 = tailBall? S st f xs l ch tail zr tauS cert d f1 f0 := by
  unfold tailBallAny?
  cases hs : l.shape
  · rfl
  · exact absurd hs h
  · rfl

theorem tailJetRay?_e_pos {n S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail tailI : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n} {f1 : FBall}
    {J : TailJet} (hJ : tailJetRay? S st f xs l ch tail tailI zr tauS cert f1 = some J) : 0 < ch.e := by
  unfold tailJetRay? at hJ
  obtain ⟨A0, hA0, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  dsimp only at hJ
  obtain ⟨lc, hlc, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  exact TailJet.mk?_e_pos hJ

theorem tailBallAny?_e_pos {n S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    {d : ClosedFormDifferential} {f1 f0 B : FBall}
    (hB : tailBallAny? S st f xs l ch tail zr tauS cert d f1 f0 = some B) : 0 < ch.e := by
  by_cases hr : l.shape = LegShape.ray
  · rw [tailBallAny?_ray hr] at hB
    obtain ⟨tailI, J, -, hJ, -⟩ := tailBallRay?_eq hB
    exact tailJetRay?_e_pos hJ
  · rw [tailBallAny?_chord hr] at hB
    exact tailBall?_e_pos hB

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.tailJetRay_sound
#print axioms CatalanCore.Uniform.Decay.Machine.tailBallRay?_sound
#print axioms CatalanCore.Uniform.Decay.Machine.lastFP_ray
