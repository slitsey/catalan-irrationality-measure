module

public import CatalanCore.Uniform.Decay.Machine.Eval.TailGen

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G1-wire, part C: the chart jet of a lift and the tail contribution

For a leg `l` with the lift `s = liftOf f x l yg c1 c0` (`yg` the glued root, `TailWire.glued_root`) and the chart
cut `t₁ = 1 - c`, the chart radius `ρ ∈ (0, 1]` is `t = tOf e c ρ = 1 - c ρ^e`. The functions of `ρ`
`V = F'(t)`, `Φ = -F(t)`, `z(t)`, `zρ = d t/d ρ · velocity` are the data of `EndJet`; their derivatives are
`V' = -chordPull (F'' dz)`, `Φ' = V zρ`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

/-- The leg parameter at the chart radius `ρ`: `t = 1 - c ρ^e`. -/
def tOf (e : ℕ) (c ρ : ℝ) : ℝ := 1 - c * ρ ^ e

theorem tOf_continuous (e : ℕ) (c : ℝ) : Continuous (tOf e c) := by
  unfold tOf; fun_prop

theorem hasDerivAt_tOf (e : ℕ) (c ρ : ℝ) : HasDerivAt (tOf e c) (-(c * e * ρ ^ (e - 1))) ρ := by
  have h : HasDerivAt (fun x : ℝ => 1 - c * x ^ e) (-(c * (e * ρ ^ (e - 1)))) ρ :=
    ((hasDerivAt_pow e ρ).const_mul c).const_sub 1
  have h' : HasDerivAt (tOf e c) (-(c * (e * ρ ^ (e - 1)))) ρ := h
  refine h'.congr_deriv ?_
  ring

theorem tOf_mem {e : ℕ} {c : ℝ} (hc0 : 0 < c) {ρ : ℝ} (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    tOf e c ρ ∈ Set.Ico (1 - c) 1 := by
  have h1 : ρ ^ e ≤ 1 := pow_le_one₀ hρ.1.le hρ.2
  have h2 : 0 < ρ ^ e := pow_pos hρ.1 e
  unfold tOf
  constructor <;> nlinarith

theorem tOf_mem_Ioo {e : ℕ} (he : 0 < e) {c : ℝ} (hc0 : 0 < c) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    tOf e c ρ ∈ Set.Ioo (1 - c) 1 := by
  have h1 : ρ ^ e < 1 := pow_lt_one₀ hρ.1.le hρ.2 he.ne'
  have h2 : 0 < ρ ^ e := pow_pos hρ.1 e
  unfold tOf
  constructor <;> nlinarith

section lift

/-- Pull a function `u` that is continuous on the window `[t₁, 1)` with `u' = H` on `(t₁, 1)` back along the chart
radius: continuous on `(0, 1]`, derivative `-(chordPull e c H)` on `(0, 1)`. Only the window is read. -/
theorem comp_tOf {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc0 : 0 < c) (ht : t₁ = 1 - c) {u H : ℝ → ℂ}
    (huc : ContinuousOn u (Set.Ico t₁ 1)) (hud : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt u (H t) t) :
    ContinuousOn (fun ρ => u (tOf e c ρ)) (Set.Ioc 0 1) ∧
    ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => u (tOf e c ρ)) (-(chordPull e c H ρ)) ρ := by
  subst ht
  refine ⟨huc.comp (tOf_continuous e c).continuousOn (fun ρ hρ => tOf_mem hc0 hρ), fun ρ hρ => ?_⟩
  have h1 := hud _ (tOf_mem_Ioo he hc0 hρ)
  have h2 : HasDerivAt (fun ρ => u (tOf e c ρ)) ((-(c * e * ρ ^ (e - 1)) : ℝ) • H (tOf e c ρ)) ρ :=
    h1.scomp ρ (hasDerivAt_tOf e c ρ)
  refine h2.congr_deriv ?_
  simp only [chordPull, tOf, Complex.real_smul]
  push_cast; ring

/-- `F'` along the chart radius, for an abstract lift read on the window `[t₁, 1)` only: continuous on `(0, 1]`
with derivative `-(chordPull (F'' dz))`. -/
theorem lift_V {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc0 : 0 < c) (ht : t₁ = 1 - c) (s : SheetLift) {G : ℝ → ℂ}
    (hvc : ContinuousOn s.value (Set.Ico t₁ 1)) (hvd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt s.value (G t) t) :
    ContinuousOn (fun ρ => s.value (tOf e c ρ)) (Set.Ioc 0 1) ∧
    ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => s.value (tOf e c ρ)) (-(chordPull e c G ρ)) ρ :=
  comp_tOf he hc0 ht hvc hvd

/-- `Φ = -F` along the chart radius, window version: derivative `V · zρ` with `zρ = chordPull (velocity)`. -/
theorem lift_Φ {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc0 : 0 < c) (ht : t₁ = 1 - c) (s : SheetLift) (v : ℂ)
    (hphc : ContinuousOn s.phase (Set.Ico t₁ 1))
    (hphd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt s.phase (s.value t * v) t) :
    ContinuousOn (fun ρ => -s.phase (tOf e c ρ)) (Set.Ioc 0 1) ∧
    ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => -s.phase (tOf e c ρ))
      (s.value (tOf e c ρ) * chordPull e c (fun _ => v) ρ) ρ := by
  obtain ⟨hc, hd⟩ := comp_tOf he hc0 ht hphc hphd
  refine ⟨hc.neg, fun ρ hρ => ?_⟩
  refine (hd ρ hρ).neg.congr_deriv ?_
  simp only [chordPull, tOf, Complex.real_smul]
  push_cast; ring

end lift

/-! ### Polynomial germs: `zρ` and `z(t(ρ))` -/

def zdGerm (e K : ℕ) (cvE : FBall) : LogLaurent :=
  LogLaurent.poly ⟨(List.range K).map fun i => if i + 1 = e then cvE else FBall.zero⟩ (K : ℤ)

theorem represents_zd {S : ℕ} (hS : 0 < S) {e K : ℕ} (he : 0 < e) (hK : e ≤ K) {cvE : FBall} {w : ℂ}
    (hw : cvE.Contains S w) :
    (zdGerm e K cvE).Represents S (fun ρ : ℝ => w * (ρ : ℂ) ^ (e - 1)) := by
  have hB : BSeries.Contains S (⟨(List.range K).map fun i => if i + 1 = e then cvE else FBall.zero⟩ : BSeries)
      (fun i => if i + 1 = e then w else 0) := by
    intro j hj
    have hj' : j < K := by simpa [BSeries.len] using hj
    simp only [BSeries.get, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hj',
      if_true, Option.map_some, Option.getD_some]
    split_ifs
    · exact hw
    · exact FBall.zero_sound S
  have := represents_poly hS hB (K : ℤ)
  have hfun : (fun ρ : ℝ => ∑ i ∈ Finset.range (⟨(List.range K).map fun i => if i + 1 = e then cvE else FBall.zero⟩ :
      BSeries).len, (if i + 1 = e then w else 0) * (ρ : ℂ) ^ i) = fun ρ : ℝ => w * (ρ : ℂ) ^ (e - 1) := by
    funext ρ
    simp only [BSeries.len, List.length_map, List.length_range]
    rw [Finset.sum_eq_single (e - 1)]
    · have : e - 1 + 1 = e := by omega
      simp [this]
    · intro i _ hi
      have : ¬ (i + 1 = e) := by omega
      simp [this]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  rw [hfun] at this
  exact this

/-- `z(t(ρ)) = z(1) - c v ρ^e` -/
def zAGerm (e K : ℕ) (pt1 cv : FBall) : LogLaurent :=
  LogLaurent.poly ⟨(List.range K).map fun i =>
    if i = 0 then pt1 else if i = e then FBall.neg cv else FBall.zero⟩ (K : ℤ)

theorem represents_zA {S : ℕ} (hS : 0 < S) {e K : ℕ} (he : 0 < e) (hK : e < K) {pt1 cv : FBall} {p w : ℂ}
    (hp : pt1.Contains S p) (hw : cv.Contains S w) :
    (zAGerm e K pt1 cv).Represents S (fun ρ : ℝ => p - w * (ρ : ℂ) ^ e) := by
  have hB : BSeries.Contains S (⟨(List.range K).map fun i =>
      if i = 0 then pt1 else if i = e then FBall.neg cv else FBall.zero⟩ : BSeries)
      (fun i => if i = 0 then p else if i = e then -w else 0) := by
    intro j hj
    have hj' : j < K := by simpa [BSeries.len] using hj
    simp only [BSeries.get, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hj',
      if_true, Option.map_some, Option.getD_some]
    split_ifs
    · exact hp
    · exact FBall.neg_sound hw
    · exact FBall.zero_sound S
  have := represents_poly hS hB (K : ℤ)
  have hfun : (fun ρ : ℝ => ∑ i ∈ Finset.range (⟨(List.range K).map fun i =>
      if i = 0 then pt1 else if i = e then FBall.neg cv else FBall.zero⟩ : BSeries).len,
      (if i = 0 then p else if i = e then -w else 0) * (ρ : ℂ) ^ i) =
      fun ρ : ℝ => p - w * (ρ : ℂ) ^ e := by
    funext ρ
    simp only [BSeries.len, List.length_map, List.length_range]
    have hg : ∀ i : ℕ, (if i = 0 then p else if i = e then -w else 0) * (ρ : ℂ) ^ i =
        (if i = 0 then p else 0) * (ρ : ℂ) ^ i + (if i = e then -w else 0) * (ρ : ℂ) ^ i := by
      intro i
      by_cases h0 : i = 0
      · subst h0; simp [he.ne]
      · simp [h0]
    simp only [hg, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
    have h0K : 0 < K := by omega
    simp [h0K, hK]
    ring
  rw [hfun] at this
  exact this



/-! ### The computed tail contribution -/

/-- The computed chart jet of a chord tail: germs of `-F'' dz`, `F'`, the chord polynomials `zρ`, `z`, `F' dz`. -/
def tailJet? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n) (f1 : FBall) :
    Option TailJet :=
  (ch.integrandGerm? S st f xs tail zr tauS cert).bind fun A0 =>
    let cq : ℚ := 1 - tail.t₁
    let cb : FBall := FBall.ofFrac S cq.num cq.den
    let cv := FBall.mul S cb (l.velocityBall S xs)
    (FBall.log? S st.newtonIters st.taylorTerms cb).bind fun lc =>
      TailJet.mk? S ch.e A0 f1 (fun K => zdGerm ch.e K (FBall.mulInt (ch.e : Int) cv))
        (fun K => zAGerm ch.e K (l.pointBall S xs 1) cv) lc

/-- The finite-part ball of the tail `∫_{t₁}^{1-ε} density` of the differentials `F' dz`, `z^k F' dz`, `F dz`, from
the balls `f1 ∋ F'(t₁)`, `f0 ∋ F(t₁)`; `none` (the row abstains) unless every computed check passes. (The
logarithmic differential, which needs the lower-bound check of `LogLaurentBound`, is in `TailWireLog`.) -/
def tailBallLin? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n)
    (d : ClosedFormDifferential) (f1 f0 : FBall) : Option FBall :=
  (tailJet? S st f xs l ch tail zr tauS cert f1).bind fun J => tailBallOfJet? S ch.e J d f0

theorem tail_fp_of_germ {S : ℕ} (hS : 0 < S) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {G : ℝ → ℂ} (hG : ContinuousOn G (Set.Ico (1 - c) 1)) {B : LogLaurent} {h : ℝ → ℂ}
    (hB : B.Represents S h) (hord : 0 ≤ B.ord) (hsimp : B.logFreeCheck = true)
    (hpull : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, chordPull e c G ρ = h ρ) {lc : FBall}
    (hlc : lc.Contains S (Real.log c)) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE e (fun ε => ∫ t in (1 - c)..(1 - ε), G t) P r L ∧
      (B.finitePartBall S e lc).Contains S L := by
  refine finitePart_of_represents_simple hS hB hord he hc hlc ?_ hsimp
  intro ε hε0 hεc
  show (∫ t in (1 - c)..(1 - ε), G t) = _
  rw [chord_cov he hc hG hε0 hεc]
  obtain ⟨r0, r1, -⟩ := cutRadius he (div_pos hε0 hc) ((div_lt_one hc).mpr hεc)
  refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
  rw [Set.uIcc_of_le r1.le] at hρ
  exact hpull ρ ⟨lt_of_lt_of_le r0 hρ.1, hρ.2⟩

/-- The chord end as a reparametrisation of the tail. -/
theorem tailFP_chord {S : ℕ} (hS : 0 < S) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) :
    TailFP S e (tOf e c) (fun ρ => c * e * ρ ^ (e - 1)) (1 - c) (fun ε => 1 - ε) (Set.Ico (1 - c) 1) c := by
  intro G B h lc hG hB hord hsimp hpull hlc
  exact tail_fp_of_germ hS he hc hG hB hord hsimp hpull hlc

/-- The chart jet of a chord tail for an ABSTRACT lift `s`, read on the tail window only (`TailWin`): the anchors
are `f1 ∋ s.value t₁`. The anchored statement `tailJet_sound` is the corollary with `s = liftOf …`. -/
theorem tailJet_sound_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {s : SheetLift} (hw : TailWin S f x l tail s) {f1 : FBall} {J : TailJet}
    (hJ : tailJet? S st f (b.toBalls S) l ch tail zr tauS cert f1 = some J)
    (hf1 : f1.Contains S (s.value tail.t₁)) :
    0 ≤ J.A2.ord ∧ 0 < ch.e ∧
    J.AV.Represents S (fun ρ => s.value (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ)) ∧
    J.zd.Represents S (chordPull ch.e (1 - (tail.t₁ : ℝ)) (fun _ => (l.at x).velocity)) ∧
    J.zA.Represents S (fun ρ => (l.at x).point (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ)) ∧
    J.A1.Represents S (fun ρ => s.value (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ) *
      chordPull ch.e (1 - (tail.t₁ : ℝ)) (fun _ => (l.at x).velocity) ρ) ∧
    J.lc.Contains S (Real.log (1 - (tail.t₁ : ℝ))) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  unfold tailJet? at hJ
  obtain ⟨A0, hA0, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  dsimp only at hJ
  obtain ⟨lc, hlc, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  have hA0r := chart_integrand_represents f hS st b cert hx l tail zr tauS ch htd hA0 hw.ht01 hw.ht1 htube s
    hw.hyc (fun t ht => ⟨hw.hroot t ht, hw.hPy t ht⟩) hw.hdisc
  set te : ℝ := (tail.t₁ : ℝ) with hte
  set c : ℝ := 1 - te with hc
  have hc0 : 0 < c := by have := hw.ht1; linarith
  have he := TailJet.mk?_e_pos hJ
  have ht : te = 1 - c := by rw [hc]; ring
  obtain ⟨hVc, hVd⟩ := lift_V he hc0 ht s (G := fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) *
    (l.at x).velocity) hw.hvc hw.hvd
  have hV1 : tOf ch.e c 1 = te := by simp [tOf, hc]
  have hf1V : f1.Contains S (s.value (tOf ch.e c 1)) := by rw [hV1]; exact hf1
  -- polynomial germs
  have hcb : (FBall.ofFrac S (1 - tail.t₁).num (1 - tail.t₁).den).Contains S (c : ℂ) := by
    have := ofFrac_rat_sound hS (1 - tail.t₁)
    simpa [hc, hte] using this
  have hvel := l.velocityBall_sound hS hxs
  have hcv := FBall.mul_sound hS hcb hvel
  have hcve := FBall.mulInt_sound (ch.e : Int) hcv
  have hzdfun : (fun ρ : ℝ => ((((ch.e : Int) : ℂ)) * ((c : ℂ) * (l.at x).velocity)) * (ρ : ℂ) ^ (ch.e - 1)) =
      chordPull ch.e c (fun _ => (l.at x).velocity) := by
    funext ρ; simp only [chordPull]; push_cast; ring
  have hpt1 := l.pointBall_sound hS hxs 1
  have hzAfun : (fun ρ : ℝ => (l.at x).point (((1 : ℚ) : ℝ)) - (c : ℂ) * (l.at x).velocity * (ρ : ℂ) ^ ch.e) =
      fun ρ => (l.at x).point (tOf ch.e c ρ) := by
    funext ρ
    rw [Leg.point_eq (l.at x) (((1 : ℚ) : ℝ)), Leg.point_eq (l.at x) (tOf ch.e c ρ)]
    simp only [tOf]; push_cast; ring
  have hcore := TailJet.mk?_sound hS hJ hA0r hVc hVd hf1V
    (zρ := chordPull ch.e c (fun _ => (l.at x).velocity))
    (zf := fun ρ => (l.at x).point (tOf ch.e c ρ))
    (fun K hK => by
      have := represents_zd hS he (by omega : ch.e ≤ K) hcve
      rwa [hzdfun] at this)
    (fun K hK => by
      have := represents_zA hS he (by omega : ch.e < K) hpt1 hcv
      rwa [hzAfun] at this)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcore
  rw [h7]
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  have := FBall.log?_sound hS hcb hlc
  have e2 : Complex.log (c : ℂ) = ((Real.log c : ℝ) : ℂ) := (Complex.ofReal_log hc0.le).symm
  rw [e2] at this
  exact this.2

/-- The anchored form of `tailJet_sound_win`: the lift is `liftOf` of a glued root, anchored at `0`, with
`TailCtx` on all of `[0, 1)`. -/
theorem tailJet_sound {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {yg : ℝ → ℂ} (c1 c0 : ℂ) (ctx : TailCtx S f x l tail yg) {f1 : FBall} {J : TailJet}
    (hJ : tailJet? S st f (b.toBalls S) l ch tail zr tauS cert f1 = some J)
    (hf1 : f1.Contains S ((liftOf f x (l.at x) yg c1 c0).value tail.t₁)) :
    0 ≤ J.A2.ord ∧ 0 < ch.e ∧
    J.AV.Represents S (fun ρ => (liftOf f x (l.at x) yg c1 c0).value (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ)) ∧
    J.zd.Represents S (chordPull ch.e (1 - (tail.t₁ : ℝ)) (fun _ => (l.at x).velocity)) ∧
    J.zA.Represents S (fun ρ => (l.at x).point (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ)) ∧
    J.A1.Represents S (fun ρ => (liftOf f x (l.at x) yg c1 c0).value (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ) *
      chordPull ch.e (1 - (tail.t₁ : ℝ)) (fun _ => (l.at x).velocity) ρ) ∧
    J.lc.Contains S (Real.log (1 - (tail.t₁ : ℝ))) :=
  tailJet_sound_win hS f st b cert hx l tail zr tauS ch htd htube (ctx.win c1 c0) hJ hf1

theorem tailBallLin?_sound_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {s : SheetLift} (hw : TailWin S f x l tail s) (d : ClosedFormDifferential)
    {f1 f0 : FBall} {B : FBall}
    (hB : tailBallLin? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B)
    (hf1 : f1.Contains S (s.value tail.t₁))
    (hf0 : f0.Contains S (s.phase tail.t₁)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
        (fun ε => ∫ t in (tail.t₁ : ℝ)..(1 - ε), f.density x d (l.at x) s t)
        P r L ∧ B.Contains S L) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, m ≤ ‖s.phase t‖) := by
  unfold tailBallLin? at hB
  obtain ⟨J, hJ, hB⟩ := Option.bind_eq_some_iff.1 hB
  have hd : d ≠ ClosedFormDifferential.logarithmicPhaseDerivative := by
    rintro rfl; simp [tailBallOfJet?] at hB
  obtain ⟨hord2, he, hAV, hzd, hzA, hA1, hlc⟩ :=
    tailJet_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw hJ hf1
  set te : ℝ := (tail.t₁ : ℝ) with hte
  set c : ℝ := 1 - te with hc
  have hc0 : 0 < c := by have := hw.ht1; linarith
  have h1c : 1 - c = te := by rw [hc]; ring
  obtain ⟨hΦc, hΦd⟩ := lift_Φ he hc0 h1c.symm s (l.at x).velocity hw.hphc hw.hphd
  have hT1 : tOf ch.e c 1 = 1 - c := by simp [tOf]
  have hf0' : f0.Contains S (s.phase (1 - c)) := by rw [h1c]; exact hf0
  have hv' : ContinuousOn s.value (Set.Ico (1 - c) 1) := by rw [h1c]; exact hw.hvc
  have hph' : ContinuousOn s.phase (Set.Ico (1 - c) 1) := by rw [h1c]; exact hw.hphc
  have := tailBallOfJet_sound hS f x (l.at x) s (tOf ch.e c) (fun ρ => c * ch.e * ρ ^ (ch.e - 1)) (1 - c)
    (fun ε => 1 - ε) (Set.Ico (1 - c) 1) c (tailFP_chord hS he hc0) hzd hzA hA1 hlc
    hv' hph' hΦc hΦd hT1 d hB hf0' hd
  rw [h1c] at this
  exact ⟨this, fun h => absurd h hd⟩

theorem tailJet?_e_pos {n S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n} {f1 : FBall} {J : TailJet}
    (hJ : tailJet? S st f xs l ch tail zr tauS cert f1 = some J) : 0 < ch.e := by
  unfold tailJet? at hJ
  obtain ⟨A0, hA0, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  dsimp only at hJ
  obtain ⟨lc, hlc, hJ⟩ := Option.bind_eq_some_iff.1 hJ
  exact TailJet.mk?_e_pos hJ

theorem tailBallLin?_e_pos {n S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    {d : ClosedFormDifferential} {f1 f0 B : FBall}
    (hB : tailBallLin? S st f xs l ch tail zr tauS cert d f1 f0 = some B) : 0 < ch.e := by
  unfold tailBallLin? at hB
  obtain ⟨J, hJ, -⟩ := Option.bind_eq_some_iff.1 hB
  exact tailJet?_e_pos hJ

end CatalanCore.Uniform.Decay.Machine
