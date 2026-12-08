module

public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurent
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTail

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset
open LogLaurent
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)

/-! ## 5. Segments: chord ends, starts by reflection, ends at infinity -/

/-- pull-back of `G dt` to the chart radius at a chord end, `t = 1 - c ρ^e` (`c = 1 - t₁`). -/
noncomputable def chordPull (e : ℕ) (c : ℝ) (G : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ((c * e * ρ ^ (e - 1) : ℝ) : ℂ) * G (1 - c * ρ ^ e)

/-- pull-back at a chord start, `t = c ρ^e` (`c = t₁`). -/
noncomputable def startPull (e : ℕ) (c : ℝ) (G : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ((c * e * ρ ^ (e - 1) : ℝ) : ℂ) * G (c * ρ ^ e)

/-- pull-back at the end `T = ∞` of a ray `z = z₀ + t d`, `w = 1/(z - z₀) = 1/(t d)`: `t = t₁ ρ^{-e}`. -/
noncomputable def rayPull (e : ℕ) (t₁ : ℝ) (G : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ((e * t₁ * ρ ^ (-(e : ℤ) - 1) : ℝ) : ℂ) * G (t₁ * ρ ^ (-(e : ℤ)))

/-- change of variables for a complex integrand along a real `C¹` map -/
theorem cov_aux {φ φ' : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (φ' x) x)
    (h' : ContinuousOn φ' (Set.uIcc a b)) {G : ℝ → ℂ} (hG : ContinuousOn G (φ '' Set.uIcc a b)) :
    ∫ x in a..b, ((φ' x : ℝ) : ℂ) * G (φ x) = ∫ u in φ a..φ b, G u := by
  have := intervalIntegral.integral_deriv_smul_comp' h h' hG
  simpa [Complex.real_smul] using this

/-- the cut-off radius `x^{1/e}`: in `(0, 1)` with `e`-th power `x` -/
theorem cutRadius {e : ℕ} (he : 0 < e) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < x ^ ((e : ℝ)⁻¹) ∧ x ^ ((e : ℝ)⁻¹) < 1 ∧ (x ^ ((e : ℝ)⁻¹)) ^ e = x := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨Real.rpow_pos_of_pos hx0 _, Real.rpow_lt_one hx0.le hx1 (inv_pos.mpr he'), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, inv_mul_cancel₀ he'.ne', Real.rpow_one]

theorem chord_cov {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ}
    (hG : ContinuousOn G (Set.Ico (1 - c) 1)) {ε : ℝ} (hε0 : 0 < ε) (hεc : ε < c) :
    ∫ t in (1 - c)..(1 - ε), G t = ∫ ρ in ((ε / c) ^ ((e : ℝ)⁻¹))..1, chordPull e c G ρ := by
  obtain ⟨r0, r1, rr⟩ := cutRadius he (div_pos hε0 hc) ((div_lt_one hc).mpr hεc)
  set r := (ε / c) ^ ((e : ℝ)⁻¹) with hr
  have hrr : c * r ^ e = ε := by rw [rr]; field_simp
  have hu : Set.uIcc r 1 = Set.Icc r 1 := Set.uIcc_of_le r1.le
  have hd : ∀ x ∈ Set.uIcc r 1, HasDerivAt (fun ρ : ℝ => 1 - c * ρ ^ e) (-(c * e * x ^ (e - 1))) x := by
    intro x _
    have := ((hasDerivAt_pow e x).const_mul c).const_sub 1
    convert this using 1; ring
  have hc' : ContinuousOn (fun x : ℝ => -(c * e * x ^ (e - 1))) (Set.uIcc r 1) :=
    Continuous.continuousOn (by fun_prop)
  have himg : (fun ρ : ℝ => 1 - c * ρ ^ e) '' Set.uIcc r 1 ⊆ Set.Ico (1 - c) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hu] at hx
    have hx0 : 0 < x := lt_of_lt_of_le r0 hx.1
    have h1 : x ^ e ≤ 1 := pow_le_one₀ hx0.le hx.2
    have h2 : 0 < x ^ e := pow_pos hx0 e
    constructor <;> nlinarith
  have key := cov_aux hd hc' (hG.mono himg)
  have e1 : (∫ x in r..1, ((-(c * e * x ^ (e - 1)) : ℝ) : ℂ) * G (1 - c * x ^ e)) =
      -∫ ρ in r..1, chordPull e c G ρ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [chordPull]; push_cast; ring
  rw [e1, one_pow, mul_one, hrr] at key
  have s : ∫ t in (1 - c)..(1 - ε), G t = -∫ t in (1 - ε)..(1 - c), G t := intervalIntegral.integral_symm _ _
  linear_combination s + key

theorem start_cov {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ}
    (hG : ContinuousOn G (Set.Ioc 0 c)) {ε : ℝ} (hε0 : 0 < ε) (hεc : ε < c) :
    ∫ t in ε..c, G t = ∫ ρ in ((ε / c) ^ ((e : ℝ)⁻¹))..1, startPull e c G ρ := by
  obtain ⟨r0, r1, rr⟩ := cutRadius he (div_pos hε0 hc) ((div_lt_one hc).mpr hεc)
  set r := (ε / c) ^ ((e : ℝ)⁻¹) with hr
  have hrr : c * r ^ e = ε := by rw [rr]; field_simp
  have hu : Set.uIcc r 1 = Set.Icc r 1 := Set.uIcc_of_le r1.le
  have hd : ∀ x ∈ Set.uIcc r 1, HasDerivAt (fun ρ : ℝ => c * ρ ^ e) (c * e * x ^ (e - 1)) x := by
    intro x _
    have := (hasDerivAt_pow e x).const_mul c
    convert this using 1; ring
  have hc' : ContinuousOn (fun x : ℝ => c * e * x ^ (e - 1)) (Set.uIcc r 1) :=
    Continuous.continuousOn (by fun_prop)
  have himg : (fun ρ : ℝ => c * ρ ^ e) '' Set.uIcc r 1 ⊆ Set.Ioc 0 c := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hu] at hx
    have hx0 : 0 < x := lt_of_lt_of_le r0 hx.1
    have h1 : x ^ e ≤ 1 := pow_le_one₀ hx0.le hx.2
    have h2 : 0 < x ^ e := pow_pos hx0 e
    constructor <;> nlinarith
  have key := cov_aux hd hc' (hG.mono himg)
  have e1 : (∫ x in r..1, ((c * e * x ^ (e - 1) : ℝ) : ℂ) * G (c * x ^ e)) =
      ∫ ρ in r..1, startPull e c G ρ := rfl
  rw [e1, one_pow, mul_one, hrr] at key
  exact key.symm

/-- starts are ends of the reversed leg: the reflection `t ↦ 1 - t` turns `startPull` into `chordPull`. -/
theorem startPull_eq_chordPull_reflect (e : ℕ) (c : ℝ) (G : ℝ → ℂ) :
    startPull e c G = chordPull e c (fun t => G (1 - t)) := by
  funext ρ
  simp only [startPull, chordPull, sub_sub_cancel]

/-- ray end: `∫_{t₁}^{1/ε} G dt`, cut-off `ε = c ρ^e` with `c = 1/t₁`. -/
theorem ray_cov {e : ℕ} (he : 0 < e) {t₁ : ℝ} (ht₁ : 0 < t₁) {G : ℝ → ℂ}
    (hG : ContinuousOn G (Set.Ici t₁)) {ε : ℝ} (hε0 : 0 < ε) (hεc : ε < 1 / t₁) :
    ∫ t in t₁..(1 / ε), G t = ∫ ρ in ((ε / (1 / t₁)) ^ ((e : ℝ)⁻¹))..1, rayPull e t₁ G ρ := by
  have hx0 : 0 < ε / (1 / t₁) := div_pos hε0 (one_div_pos.mpr ht₁)
  have hx1 : ε / (1 / t₁) < 1 := (div_lt_one (one_div_pos.mpr ht₁)).mpr hεc
  obtain ⟨r0, r1, rr⟩ := cutRadius he hx0 hx1
  set r := (ε / (1 / t₁)) ^ ((e : ℝ)⁻¹) with hr
  have hrr : t₁ * (r ^ e)⁻¹ = 1 / ε := by
    rw [rr]; field_simp
  have hu : Set.uIcc r 1 = Set.Icc r 1 := Set.uIcc_of_le r1.le
  have hd : ∀ x ∈ Set.uIcc r 1, HasDerivAt (fun ρ : ℝ => t₁ * ρ ^ (-(e : ℤ)))
      (-(e * t₁ * x ^ (-(e : ℤ) - 1))) x := by
    intro x hx
    rw [hu] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le r0 hx.1).ne'
    have := (hasDerivAt_zpow (-(e : ℤ)) x (Or.inl hx0)).const_mul t₁
    convert this using 1; push_cast; ring
  have hc' : ContinuousOn (fun x : ℝ => -(e * t₁ * x ^ (-(e : ℤ) - 1))) (Set.uIcc r 1) := by
    rw [hu]
    refine ContinuousOn.neg (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.zpow₀ continuousOn_id _ fun x hx => Or.inl (lt_of_lt_of_le r0 hx.1).ne'
  have himg : (fun ρ : ℝ => t₁ * ρ ^ (-(e : ℤ))) '' Set.uIcc r 1 ⊆ Set.Ici t₁ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hu] at hx
    have hx0 : 0 < x := lt_of_lt_of_le r0 hx.1
    have h1 : x ^ e ≤ 1 := pow_le_one₀ hx0.le hx.2
    have h2 : 0 < x ^ e := pow_pos hx0 e
    show t₁ ≤ t₁ * x ^ (-(e : ℤ))
    rw [zpow_neg, zpow_natCast]
    have : 1 ≤ (x ^ e)⁻¹ := one_le_inv_iff₀.mpr ⟨h2, h1⟩
    nlinarith
  have key := cov_aux hd hc' (hG.mono himg)
  have e1 : (∫ x in r..1, ((-(e * t₁ * x ^ (-(e : ℤ) - 1)) : ℝ) : ℂ) * G (t₁ * x ^ (-(e : ℤ)))) =
      -∫ ρ in r..1, rayPull e t₁ G ρ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [rayPull]; push_cast; ring
  have h1 : t₁ * (1 : ℝ) ^ (-(e : ℤ)) = t₁ := by simp
  have h2 : t₁ * r ^ (-(e : ℤ)) = 1 / ε := by rw [zpow_neg, zpow_natCast]; exact hrr
  rw [e1, h1, h2] at key
  have s : ∫ t in t₁..(1 / ε), G t = -∫ t in (1 / ε)..t₁, G t := intervalIntegral.integral_symm _ _
  linear_combination s + key


/-- chord ends, starts and ray ends are the same theorem (`finitePart_of_represents`), differing in the pull-back. -/
theorem finitePart_chord_end {S : ℕ} (hS : 0 < S) {A : LogLaurent} {G : ℝ → ℂ} {e : ℕ} (he : 0 < e) {c : ℝ}
    (hc : 0 < c) (hG : ContinuousOn G (Set.Ico (1 - c) 1)) (hA : A.Represents S (chordPull e c G))
    (hord : 0 ≤ A.ord) {lc : FBall} (hlc : lc.Contains S (Real.log c)) :
    FPEncl S e lc A (fun ε => ∫ t in (1 - c)..(1 - ε), G t) := by
  exact finitePart_of_represents hS hA hord he hc hlc (fun ε h0 h1 => chord_cov he hc hG h0 h1)

theorem finitePart_chord_start {S : ℕ} (hS : 0 < S) {A : LogLaurent} {G : ℝ → ℂ} {e : ℕ} (he : 0 < e) {c : ℝ}
    (hc : 0 < c) (hG : ContinuousOn G (Set.Ioc 0 c)) (hA : A.Represents S (startPull e c G))
    (hord : 0 ≤ A.ord) {lc : FBall} (hlc : lc.Contains S (Real.log c)) :
    FPEncl S e lc A (fun ε => ∫ t in ε..c, G t) := by
  exact finitePart_of_represents hS hA hord he hc hlc
    (fun ε h0 h1 => start_cov he hc hG h0 h1)

theorem finitePart_ray_end {S : ℕ} (hS : 0 < S) {A : LogLaurent} {G : ℝ → ℂ} {e : ℕ} (he : 0 < e) {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hG : ContinuousOn G (Set.Ici t₁)) (hA : A.Represents S (rayPull e t₁ G))
    (hord : 0 ≤ A.ord) {lc : FBall} (hlc : lc.Contains S (Real.log (1 / t₁))) :
    FPEncl S e lc A (fun ε => ∫ t in t₁..(1 / ε), G t) := by
  exact finitePart_of_represents hS hA hord he (one_div_pos.mpr ht₁) hlc
    (fun ε h0 h1 => ray_cov he ht₁ hG h0 h1)

/-! ## 6. The base instance: the germ of `F'' dz` from the chart (replaces the body of `finitePart_chart`) -/

/-- the germ of the pulled-back `F'' dz` of a valid chart (same data as `tailEnclosure?`; the guards
`ch.e ∈ {1,2}`, `¬ invZ` of `EndChart.valid`/`tauStar?` are lifted in Phase 2 by the e-th root ball and the
inversion centre): exponents `j - q` with coefficients `-b_j τ*^{j+1-q}` (the sign of `ρ'(t)`: `chordPull = -lauG`) and the Cauchy remainder. -/
def _root_.CatalanCore.Uniform.Decay.Machine.EndChart.integrandGerm? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n) (cert : PrincipalCert n) : Option LogLaurent :=
  if ch.valid S st f xs cert tail zr tauS then
    (ch.wDisc? S st f xs tail tauS).bind fun W =>
    let Zτ := tauDisc tauS
    let Q := ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1
    let Rc := ch.differential f.secondDerivative
    let bn := Rc.num.blowUp ch.a ch.kap ch.y0 ch.e ch.k
    let bd := Rc.den.blowUp ch.a ch.kap ch.y0 ch.e ch.k
    let m0 : ℤ := (bn.2 : ℤ) + (ch.e : ℤ) - 1 - (bd.2 : ℤ)
    let q : ℕ := (-m0).toNat
    let extra : ℕ := (m0 + q).toNat
    let K : ℕ := q + st.taylorTerms + 1
    (FBall.inv? S ((Q.pder .y).evalBall S xs FBall.zero W)).bind fun idB =>
    let Y := BSeries.padTo K (BSeries.rootStep S (coefSeries S Q xs K) Q.deg K W idB K)
    let Nb := BSeries.evalBS S (coefSeries S bn.1 xs K) bn.1.deg Y
    let Db := BSeries.evalBS S (coefSeries S bd.1 xs K) bd.1.deg Y
    (BSeries.inv? S Db).bind fun Ib =>
    let kb := ch.kap.evalBall S xs
    let Bb := BSeries.scale S (FBall.mulInt (-(ch.e : Int)) kb) (BSeries.shift extra (BSeries.mul S Nb Ib))
    (FBall.inv? S (bd.1.evalBall S xs Zτ W)).bind fun Iball =>
    (FBall.inv? S tauS).bind fun invTau =>
      let Rq : ℚ := FBall.normUp S Zτ
      let Mq : ℚ := Rq ^ extra * ch.e * FBall.normUp S kb * FBall.normUp S (bn.1.evalBall S xs Zτ W) *
        FBall.normUp S Iball
      some ⟨q, [⟨(List.range K).map fun j =>
          FBall.mul S (Bb.get j) (if q ≤ j + 1 then FBall.pow S tauS (j + 1 - q) else FBall.pow S invTau (q - 1 - j))⟩],
        (K : ℤ) - q, (2 * Mq / Rq ^ K) * FBall.normUp S tauS ^ (K + 1 - q)⟩
  else none

theorem _root_.CatalanCore.Uniform.Decay.Machine.EndChart.integrandGerm?_valid {n : ℕ} {S : ℕ} {st : Settings}
    {f : CurveForm n} {xs : Fin n → FBall} {tail : TubePiece} {zr tauS : FBall} {ch : EndChart n}
    {cert : PrincipalCert n} {A : LogLaurent} (h : ch.integrandGerm? S st f xs tail zr tauS cert = some A) :
    ch.valid S st f xs cert tail zr tauS = true := by
  by_contra hv
  simp [EndChart.integrandGerm?, hv] at h

/-! ### Analytic pieces of the chart germ -/

theorem lau_term {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (b : ℂ) (q j : ℕ) :
    y * ((x * y) ^ q)⁻¹ * (b * (x * y) ^ j) = b * y ^ ((j : ℤ) + 1 - q) * x ^ ((j : ℤ) - q) := by
  have h1 : y * ((x * y) ^ q)⁻¹ * (b * (x * y) ^ j) = b * (y * (x * y) ^ ((j : ℤ) - q)) := by
    rw [zpow_sub₀ (mul_ne_zero hx hy), zpow_natCast, zpow_natCast]
    ring
  rw [h1, mul_zpow, show ((j : ℤ) + 1 - q) = ((j : ℤ) - q) + 1 by ring, zpow_add_one₀ hy]
  ring

/-- the exact expansion of the chart integrand: explicit Laurent part plus `lauR` -/
theorem lauG_expand {q K : ℕ} (bt : ℕ → ℂ) (body : ℂ → ℂ) {τs : ℂ} (hτ : τs ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    lauG q body τs ρ = (∑ j ∈ range K, bt j * τs ^ ((j : ℤ) + 1 - q) * (ρ : ℂ) ^ ((j : ℤ) - q)) +
      lauR q K bt body τs ρ := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hbody : body ((ρ : ℂ) * τs) =
      lauRem K bt body τs ρ + ∑ j ∈ range K, bt j * ((ρ : ℂ) * τs) ^ j := by
    unfold lauRem; ring
  have hsum : ∑ j ∈ range K, τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * (bt j * ((ρ : ℂ) * τs) ^ j) =
      ∑ j ∈ range K, bt j * τs ^ ((j : ℤ) + 1 - q) * (ρ : ℂ) ^ ((j : ℤ) - q) :=
    Finset.sum_congr rfl fun j _ => lau_term hρc hτ (bt j) q j
  unfold lauG lauR
  rw [hbody, mul_add, Finset.mul_sum, hsum]
  ring

theorem chart_germ_estimate {q K : ℕ} (hqK : q ≤ K) (bt : ℕ → ℂ) {body : ℂ → ℂ} {τs : ℂ} (hτ : τs ≠ 0)
    {rem : ℝ}
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K bt body τs ρ‖ ≤ rem * (ρ * ‖τs‖) ^ K) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ‖-(lauG q body τs ρ) - ∑ j ∈ range K, (-bt j * τs ^ ((j : ℤ) + 1 - q)) * (ρ : ℂ) ^ ((j : ℤ) - q)‖ ≤
      rem * ‖τs‖ ^ (K + 1 - q) * ρ ^ (K - q) := by
  have e1 : ∑ j ∈ range K, (-bt j * τs ^ ((j : ℤ) + 1 - q)) * (ρ : ℂ) ^ ((j : ℤ) - q) =
      -∑ j ∈ range K, bt j * τs ^ ((j : ℤ) + 1 - q) * (ρ : ℂ) ^ ((j : ℤ) - q) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, lauG_expand (K := K) bt body hτ hρ]
  have e2 : -(∑ j ∈ range K, bt j * τs ^ ((j : ℤ) + 1 - q) * (ρ : ℂ) ^ ((j : ℤ) - q) +
        lauR q K bt body τs ρ) -
      -∑ j ∈ range K, bt j * τs ^ ((j : ℤ) + 1 - q) * (ρ : ℂ) ^ ((j : ℤ) - q) =
      -lauR q K bt body τs ρ := by ring
  rw [e2, norm_neg]
  exact lauR_bound hqK bt body hτ hrem hρ hρ1

theorem lauG_continuousOn {q : ℕ} {body : ℂ → ℂ} {τs : ℂ} (hτ : τs ≠ 0)
    (hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1)) :
    ContinuousOn (lauG q body τs) (Set.Ioc 0 1) := by
  have hinv : ContinuousOn (fun ρ : ℝ => (((ρ : ℂ) * τs) ^ q)⁻¹) (Set.Ioc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) (fun ρ hρ => ?_)
    exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hρ.1.ne') hτ)
  exact (continuousOn_const.mul hinv).mul (hcont.mono Set.Ioc_subset_Icc_self)

/-- the pulled-back chord integrand is minus the chart Laurent integrand -/
theorem chordPull_eq_neg_lauG {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {G : ℝ → ℂ}
    {q : ℕ} {body : ℂ → ℂ} {τs : ℂ}
    (hG : ∀ t ∈ Set.Ico t₁ 1, G t = (tailRhoD e c t : ℂ) * lauG q body τs (tailRho e c t)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : chordPull e c G ρ = -(lauG q body τs ρ) := by
  have hρe : 0 < ρ ^ e := pow_pos hρ e
  have hρe1 : ρ ^ e ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hc0 : c ≠ 0 := hc.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have h1c : (1 - (1 - c * ρ ^ e)) / c = ρ ^ e := by
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hc0]
  have hmem : (1 - c * ρ ^ e) ∈ Set.Ico t₁ 1 := by
    constructor <;> nlinarith
  have hrho : tailRho e c (1 - c * ρ ^ e) = ρ := by
    unfold tailRho
    rw [h1c]
    exact Real.pow_rpow_inv_natCast hρ.le he.ne'
  have hrhoD : tailRhoD e c (1 - c * ρ ^ e) = (-1 / c) * (e : ℝ)⁻¹ * (ρ / ρ ^ e) := by
    unfold tailRhoD
    rw [h1c, Real.rpow_sub_one hρe.ne', Real.pow_rpow_inv_natCast hρ.le he.ne']
  have hreal : c * e * ρ ^ (e - 1) * tailRhoD e c (1 - c * ρ ^ e) = -1 := by
    rw [hrhoD]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he' : ((e' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have he'' : (e' : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, pow_succ]
    first | (field_simp; done) | (field_simp; ring)
  unfold chordPull
  rw [hG _ hmem, hrho, ← mul_assoc, ← Complex.ofReal_mul, hreal]
  simp

theorem zpow_ball {S : ℕ} (hS : 0 < S) {tauS invTau : FBall} {τs : ℂ} (hτ : tauS.Contains S τs)
    (hinv : invTau.Contains S τs⁻¹) (q j : ℕ) :
    (if q ≤ j + 1 then FBall.pow S tauS (j + 1 - q) else FBall.pow S invTau (q - 1 - j)).Contains S
      (τs ^ ((j : ℤ) + 1 - q)) := by
  split_ifs with h
  · have e : ((j : ℤ) + 1 - q) = ((j + 1 - q : ℕ) : ℤ) := by omega
    rw [e, zpow_natCast]
    exact FBall.pow_sound hS hτ _
  · have e : ((j : ℤ) + 1 - q) = -((q - 1 - j : ℕ) : ℤ) := by omega
    rw [e, zpow_neg, zpow_natCast, ← inv_pow]
    exact FBall.pow_sound hS hinv _

theorem evalAt_single (q : ℕ) (B : BSeries) (o : ℤ) (r : ℚ) (a : ℕ → ℕ → ℂ) (ρ : ℝ) :
    (⟨q, [B], o, r⟩ : LogLaurent).evalAt a ρ = ∑ i ∈ range B.len, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - q) := by
  simp [LogLaurent.evalAt, LogLaurent.ser]

theorem ser_single (q : ℕ) (B : BSeries) (o : ℤ) (r : ℚ) (l : ℕ) :
    (⟨q, [B], o, r⟩ : LogLaurent).ser l = if l = 0 then B else ⟨[]⟩ := by
  cases l <;> simp [LogLaurent.ser]

/-- the abstract germ statement of the chart integrand: coefficients `-b_j τ*^{j+1-q}` (balls `g j`) -/
theorem represents_of_chart {S K q : ℕ} (hS : 0 < S) (hqK : q ≤ K) {bt : ℕ → ℂ} {body : ℂ → ℂ} {τs : ℂ}
    (hτ : τs ≠ 0) {g : ℕ → FBall} {rem : ℚ} (hrem0 : 0 ≤ rem) {f : ℝ → ℂ} {rem0 : ℝ}
    (hg : ∀ j, j < K → (g j).Contains S (-bt j * τs ^ ((j : ℤ) + 1 - q)))
    (hf : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → f ρ = -(lauG q body τs ρ))
    (hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1))
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K bt body τs ρ‖ ≤ rem0 * (ρ * ‖τs‖) ^ K)
    (hrem0' : 0 ≤ rem0) (hbound : rem0 * ‖τs‖ ^ (K + 1 - q) ≤ (rem : ℝ)) :
    (⟨q, [⟨(List.range K).map g⟩], (K : ℤ) - q, rem⟩ : LogLaurent).Represents S f := by
  have hlen : (⟨(List.range K).map g⟩ : BSeries).len = K := by simp [BSeries.len]
  refine ⟨fun l i => if l = 0 then -bt i * τs ^ ((i : ℤ) + 1 - q) else 0, ?_, hrem0, ?_, ?_⟩
  · intro l
    rw [ser_single]
    by_cases hl : l = 0
    · rw [if_pos hl]
      subst hl
      intro j hj
      have hj' : j < K := by rwa [hlen] at hj
      have : (⟨(List.range K).map g⟩ : BSeries).get j = g j := by
        simp [BSeries.get, List.getD_eq_getElem?_getD, hj']
      rw [this]
      simpa using hg j hj'
    · rw [if_neg hl]
      intro j hj
      simp [BSeries.len] at hj
  · exact ((lauG_continuousOn hτ hcont).neg).congr fun ρ hρ => hf ρ hρ.1 hρ.2
  · intro ρ hρ
    rw [evalAt_single, hlen]
    simp only [if_true]
    rw [hf ρ hρ.1 hρ.2]
    refine (chart_germ_estimate hqK bt hτ hrem hρ.1 hρ.2).trans ?_
    have e : ρ ^ ((K : ℤ) - q) = ρ ^ (K - q) := by
      rw [← Nat.cast_sub hqK, zpow_natCast]
    show _ ≤ (rem : ℝ) * ρ ^ ((K : ℤ) - q)
    rw [e]
    exact mul_le_mul_of_nonneg_right hbound (pow_nonneg hρ.1.le _)

/-- T9 restated: for a valid chart the pulled-back `F'' dz` along the lift is represented by the chart germ.
The conclusion `Represents` replaces the T9 conclusion `HasFinitePartE …` (derived by `finitePart_chord_end`). -/
theorem chart_integrand_represents {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {A : LogLaurent}
    (hA : ch.integrandGerm? S st f (b.toBalls S) tail zr tauS cert = some A)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1))
    (hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)) :
    A.Represents S (chordPull ch.e (1 - (tail.t₁ : ℝ))
      (fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity)) := by
  classical
  have hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true := EndChart.integrandGerm?_valid hA
  set xs := b.toBalls S with hxsdef
  have hxs : ∀ j, (xs j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨-, htau⟩ := htd
  obtain ⟨hZ, hY, hshape, hfin, he, τs, hτsc, hτs0, hτs⟩ := EndChart.tauStar?_sound hS hxs htau
  obtain ⟨W, hwd, -, -, -, hkraw, -, -⟩ := EndChart.valid_spec hv
  have he0 : 0 < ch.e := by omega
  have hPc : ch.curve f.poly = f.poly := by simp [EndChart.curve, hZ, hY]
  have hdiff : ch.differential f.secondDerivative = f.secondDerivative := by
    simp [EndChart.differential, hZ, hY]
  rw [hPc] at hkraw
  have hsub : 0 < 1 - (tail.t₁ : ℝ) := by linarith
  set Qb := f.poly.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hQb
  set bnb := f.secondDerivative.num.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hbnb
  set bdb := f.secondDerivative.den.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hbdb
  have hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ Qb.2 * Qb.1.eval x τ w =
      f.poly.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) :=
    fun τ w hτ => CurvePoly.blowUp_eval_proved f.poly ch.a ch.kap ch.y0 ch.e ch.k x τ w hτ
  -- the exponents of the Laurent model
  set m0 : ℤ := (bnb.2 : ℤ) + (ch.e : ℤ) - 1 - (bdb.2 : ℤ) with hm0
  set q : ℕ := (-m0).toNat with hq
  set extra : ℕ := (m0 + q).toNat with hextra
  set K : ℕ := q + st.taylorTerms + 1 with hK
  have hqK : q ≤ K := by omega
  have hnat : bnb.2 + (ch.e - 1) + q = bdb.2 + extra :=
    nat_balance (by omega) hm0 hq hextra
  -- unfold the germ
  have hA' := hA
  unfold EndChart.integrandGerm? at hA'
  rw [if_pos hv, hwd, hdiff, hPc] at hA'
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hA'
  obtain ⟨idB, hidB, Ib, hIb, Iball, hIball, invTau, hinvTau, hAeq⟩ := hA'
  -- radii
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = ((2 * (tauS.l1 + tauS.rad) + 1 : ℕ) : ℝ) / S := ⟨_, rfl⟩
  have hRpos : 0 < Rr := by
    rw [hRr]
    have h1 : (0 : ℝ) < ((2 * (tauS.l1 + tauS.rad) + 1 : ℕ) : ℝ) := by positivity
    exact div_pos h1 (by exact_mod_cast hS)
  have hball : ∀ τ : ℂ, τ ∈ Metric.closedBall (0 : ℂ) Rr ↔ (tauDisc tauS).Contains S τ := by
    intro τ
    rw [mem_closedBall_zero_iff, tauDisc_contains_iff, hRr]
  have hτsR : ‖τs‖ ≤ Rr / 2 := by rw [hRr]; exact norm_le_half_tauDisc hS hτsc
  have hτsb : τs ∈ Metric.closedBall (0 : ℂ) Rr := mem_closedBall_zero_iff.mpr (by linarith)
  -- the Krawczyk data on the disc
  let Wset : Set ℂ := {v | W.Contains S v}
  have hWc : IsCompact Wset := by
    have h : Wset = Metric.closedBall (W.cen S) ((W.rad : ℝ) / S) := by
      ext v; simp [Wset, FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
    rw [h]; exact isCompact_closedBall _ _
  have hT : ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, ∃! v, v ∈ Wset ∧ Qb.1.eval x τ v = 0 := fun τ hτ =>
    (krawczykDisc_sound hS hxs ((hball τ).mp hτ) hkraw).1
  have hsimp : ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, ∀ v ∈ Wset, Qb.1.eval x τ v = 0 →
      (Qb.1.pder .y).eval x τ v ≠ 0 := fun τ hτ v hv' hq' =>
    (krawczykDisc_sound hS hxs ((hball τ).mp hτ) hkraw).2 v hv' hq'
  have hid : ∀ v ∈ Wset, idB.Contains S ((Qb.1.pder .y).eval x 0 v)⁻¹ := by
    intro v hv'
    have h1 := CurvePoly.evalBall_sound hS (Qb.1.pder .y) hxs (FBall.zero_sound S) hv'
    exact (FBall.inv?_sound hS h1 hidB).2
  obtain ⟨w, bco, hwW, hwu, hwc, hwd', hwt, -, -, hroots⟩ := chart_root_balls hS Qb.1 hxs hRpos hWc
    (Mw := ((FBall.normUp S W : ℚ) : ℝ)) (fun v hv' => FBall.norm_le_normUp hS hv') hT hsimp K
    (W0 := W) (idB := idB) (fun v hv' => hv') hid
  -- the lift is the chart branch
  have hzleg : ∀ t : ℝ, (l.at x).point t = cpt x ch.a +
      cpt x ch.kap * τs ^ ch.e * (((1 - t) / (1 - (tail.t₁ : ℝ)) : ℝ) : ℂ) := by
    intro t
    have hv' : (l.at x).velocity = cpt x ch.a - cpt x l.start := by
      unfold Leg.velocity
      cases hsh : l.shape <;> simp [LegSpec.at, hsh, hfin] at hshape ⊢
    have h1 := hτs
    rw [Leg.point_eq, hv'] at h1
    rw [Leg.point_eq, hv']
    have hne : (1 : ℂ) - (tail.t₁ : ℂ) ≠ 0 := by
      intro h
      have h' : (1 : ℝ) - (tail.t₁ : ℝ) = 0 := by exact_mod_cast h
      linarith
    have hst : (l.at x).start = cpt x l.start := rfl
    rw [hst] at h1 ⊢
    rw [h1]
    push_cast
    field_simp
    ring
  have hvel : (l.at x).velocity = -(cpt x ch.kap * τs ^ ch.e) / (((1 - (tail.t₁ : ℝ) : ℝ)) : ℂ) := by
    have e1 : ((1 - (1 : ℝ)) / (1 - (tail.t₁ : ℝ)) : ℝ) = 0 := by simp
    have e0 : ((1 - (0 : ℝ)) / (1 - (tail.t₁ : ℝ)) : ℝ) = 1 / (1 - (tail.t₁ : ℝ)) := by simp
    have hd : (l.at x).velocity = (l.at x).point 1 - (l.at x).point 0 := by
      rw [Leg.point_eq, Leg.point_eq]; push_cast; ring
    rw [hd, hzleg 1, hzleg 0, e1, e0]
    push_cast
    ring
  have hz1 : (l.at x).point (tail.t₁ : ℝ) = cpt x ch.a + cpt x ch.kap * τs ^ ch.e := by
    rw [hτs]; ring
  have hhand := EndChart.wDisc?_spec hwd
  have hsy : s.y (tail.t₁ : ℝ) = cpt x ch.y0 + τs ^ ch.k * w τs := by
    obtain ⟨v, ⟨hvW, hvq⟩, -⟩ := hT τs hτsb
    have hvw : v = w τs := hwu τs hτsb v hvW hvq
    have hy1 : f.poly.eval x ((l.at x).point (tail.t₁ : ℝ)) (cpt x ch.y0 + τs ^ ch.k * v) = 0 := by
      have h1 := hblow τs v hτs0
      rw [hvq, mul_zero] at h1
      rw [hz1]; exact h1.symm
    have hy1disc : tail.disc.Contains S (cpt x ch.y0 + τs ^ ch.k * v) :=
      fballSubset_sound hS hhand
        (FBall.add_sound (cexprEvalBall_sound hS hxs ch.y0)
          (FBall.mul_sound hS (FBall.pow_sound hS hτsc ch.k) hvW))
    have hsT1 : tail.disc.Contains S (s.y (tail.t₁ : ℝ)) := by
      have hcl : IsClosed {y : ℂ | tail.disc.Contains S y} := by
        have h : {y : ℂ | tail.disc.Contains S y} =
            Metric.closedBall (tail.disc.cen S) ((tail.disc.rad : ℝ) / S) := by
          ext y; simp [FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
        rw [h]; exact Metric.isClosed_closedBall
      have hcw : ContinuousAt s.y (tail.t₁ : ℝ) := hsc.continuousAt (Ioo_mem_nhds ht01 ht1)
      have hcw' : Filter.Tendsto s.y (nhdsWithin (tail.t₁ : ℝ) (Set.Iio (tail.t₁ : ℝ)))
          (nhds (s.y tail.t₁)) :=
        hcw.tendsto.mono_left nhdsWithin_le_nhds
      refine hcl.mem_of_tendsto hcw' ?_
      filter_upwards [Ioo_mem_nhdsLT ht01] with t ht using hdisc t ht
    have huniq := (krawczykDisc_sound hS hxs
      (LegSpec.pieceBall_sound hS l hxs tail.t₀ tail.t₁ (t := (tail.t₁ : ℝ)) ⟨ht01.le, le_rfl⟩) htube).1
    have h2 : s.y (tail.t₁ : ℝ) = cpt x ch.y0 + τs ^ ch.k * v :=
      huniq.unique ⟨hsT1, (hs _ ⟨ht01, ht1⟩).1⟩ ⟨hy1disc, hy1⟩
    rw [h2, hvw]
  have hlift := tail_lift_eq f.poly Qb.1 x Qb.2 ch.e ch.k (by omega) (cpt x ch.a) (cpt x ch.kap)
    (cpt x ch.y0) hblow hwc (fun τ hτ => (hwW τ hτ).2) hτs0 (by linarith) (l.at x).continuous_point ht1
    hzleg ht01 hsc (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2) hsy
  -- ball facts
  have hbd0 : ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, bdb.1.eval x τ (w τ) ≠ 0 := by
    intro τ hτ
    have hb1 := CurvePoly.evalBall_sound hS bdb.1 hxs ((hball τ).mp hτ) (hwW τ hτ).1
    exact (FBall.inv?_sound hS hb1 hIball).1
  set pp : Polynomial ℂ := Polynomial.C ((ch.e : ℂ) * cpt x ch.kap) * Polynomial.X ^ extra with hpp
  have hpev : ∀ τ : ℂ, pp.eval τ = τ ^ extra * ((ch.e : ℂ) * cpt x ch.kap) := by
    intro τ
    simp only [hpp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  set body : ℂ → ℂ := fun τ => pp.eval τ * (bnb.1.eval x τ (w τ) / bdb.1.eval x τ (w τ)) with hbodydef
  obtain ⟨hbc, hbd, hbt, hδ0⟩ := body_analytic x bnb.1 bdb.1 pp hRpos hwc hwd' hwt hbd0
  set bt : ℕ → ℂ := fun j => PowerSeries.coeff j
    ((pp : PowerSeries ℂ) * (chartSer bnb.1 x bco * (chartSer bdb.1 x bco)⁻¹)) with hbtdef
  -- the bound on the circle
  set Rq : ℚ := FBall.normUp S (tauDisc tauS) with hRq
  set Mq : ℚ := Rq ^ extra * ch.e * FBall.normUp S (ch.kap.evalBall S xs) *
    FBall.normUp S (bnb.1.evalBall S xs (tauDisc tauS) W) * FBall.normUp S Iball with hMq
  have hRqR : ((Rq : ℚ) : ℝ) = Rr := by
    rw [hRr]
    have h1 : ((tauDisc tauS).l1 + (tauDisc tauS).rad : ℕ) = 2 * (tauS.l1 + tauS.rad) + 1 := by
      simp [tauDisc, FBall.l1]
    simp only [hRq, FBall.normUp]
    rw [h1]
    push_cast
    first | done | ring
  have hnu : ∀ bb : FBall, 0 ≤ FBall.normUp S bb := fun bb => by unfold FBall.normUp; positivity
  have hRq0 : 0 ≤ Rq := hnu _
  have hMq0' : 0 ≤ Mq := by
    rw [hMq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hRq0 _) (Nat.cast_nonneg _))
      (hnu _)) (hnu _)) (hnu _)
  have hMq0 : (0 : ℝ) ≤ (Mq : ℝ) := Rat.cast_nonneg.mpr hMq0'
  have hMbound : ∀ τ : ℂ, ‖τ‖ = Rr → ‖body τ‖ ≤ (Mq : ℝ) := by
    intro τ hτ
    have hτb : τ ∈ Metric.closedBall (0 : ℂ) Rr := mem_closedBall_zero_iff.mpr hτ.le
    have hτd := (hball τ).mp hτb
    have hwτ := (hwW τ hτb).1
    have hN := FBall.norm_le_normUp hS (CurvePoly.evalBall_sound hS bnb.1 hxs hτd hwτ)
    have hIn := FBall.norm_le_normUp hS
      (FBall.inv?_sound hS (CurvePoly.evalBall_sound hS bdb.1 hxs hτd hwτ) hIball).2
    have hκ := FBall.norm_le_normUp hS (cexprEvalBall_sound hS hxs ch.kap)
    have hMqR : ((Mq : ℚ) : ℝ) = Rr ^ extra * (((ch.e : ℕ) : ℝ) * ((FBall.normUp S (ch.kap.evalBall S xs) : ℚ) : ℝ)) *
        ((((FBall.normUp S (bnb.1.evalBall S xs (tauDisc tauS) W) : ℚ) : ℝ)) *
          ((FBall.normUp S Iball : ℚ) : ℝ)) := by
      rw [hMq]
      push_cast
      rw [← hRqR]
      ring
    have hbτ : body τ = τ ^ extra * ((ch.e : ℂ) * cpt x ch.kap) *
        (bnb.1.eval x τ (w τ) * (bdb.1.eval x τ (w τ))⁻¹) := by
      show pp.eval τ * (bnb.1.eval x τ (w τ) / bdb.1.eval x τ (w τ)) = _
      rw [hpev, div_eq_mul_inv]
    rw [hMqR, hbτ, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_natCast, hτ]
    have hpw : 0 ≤ Rr ^ extra := pow_nonneg hRpos.le _
    have hnk : 0 ≤ ((FBall.normUp S (ch.kap.evalBall S xs) : ℚ) : ℝ) := Rat.cast_nonneg.mpr (hnu _)
    have hnN : 0 ≤ ((FBall.normUp S (bnb.1.evalBall S xs (tauDisc tauS) W) : ℚ) : ℝ) :=
      Rat.cast_nonneg.mpr (hnu _)
    have hnI : 0 ≤ ((FBall.normUp S Iball : ℚ) : ℝ) := Rat.cast_nonneg.mpr (hnu _)
    have hce : (0 : ℝ) ≤ ((ch.e : ℕ) : ℝ) := Nat.cast_nonneg _
    refine mul_le_mul (mul_le_mul le_rfl (mul_le_mul le_rfl hκ (norm_nonneg _) hce)
      (mul_nonneg hce (norm_nonneg _)) hpw) (mul_le_mul hN hIn (norm_nonneg _) hnN)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hpw (mul_nonneg hce hnk))
  obtain ⟨b', hb't, -, hb'rem⟩ := Eval.cauchy_taylor hRpos hMq0 hbc hbd hMbound
  have hbb : b' = bt := Eval.IsTaylor.unique hb't hbt
  -- the series on balls
  set Y := BSeries.padTo K (BSeries.rootStep S (coefSeries S Qb.1 xs K) Qb.1.deg K W idB K) with hYdef
  have hYlen : Y.len = K := BSeries.padTo_len (by simp [BSeries.length_rootStep])
  have hYc : Y.Contains S (fun j => PowerSeries.coeff j (PowerSeries.mk bco)) := by
    refine BSeries.padTo_contains (by simp [BSeries.length_rootStep]) ?_
    intro j hj
    rw [PowerSeries.coeff_mk]
    exact hroots j hj
  have hlq : ∀ (P : CurvePoly n) (k : ℕ), Y.len ≤ (coefSeries S P xs K k).len := by
    intro P k; rw [hYlen]; simp [coefSeries, BSeries.len]
  set Nb := BSeries.evalBS S (coefSeries S bnb.1 xs K) bnb.1.deg Y with hNbdef
  set Db := BSeries.evalBS S (coefSeries S bdb.1 xs K) bdb.1.deg Y with hDbdef
  have hIb' : BSeries.inv? S Db = some Ib := hIb
  have hNb : Nb.Contains S (fun j => PowerSeries.coeff j (chartSer bnb.1 x bco)) :=
    BSeries.evalBS_sound hS (fun k => ((CFP.toPolynomial (bnb.1.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ))
      (coefSeries S bnb.1 xs K) bnb.1.deg (fun k => coefSeries_sound hS bnb.1 hxs K k) hYc
      (fun k => hlq bnb.1 k)
  have hDb : Db.Contains S (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco)) :=
    BSeries.evalBS_sound hS (fun k => ((CFP.toPolynomial (bdb.1.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ))
      (coefSeries S bdb.1 xs K) bdb.1.deg (fun k => coefSeries_sound hS bdb.1 hxs K k) hYc
      (fun k => hlq bdb.1 k)
  have hinv : ∀ k, BSeries.seqMul (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco))
      (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco)⁻¹) k = if k = 0 then 1 else 0 := by
    intro k
    rw [← BSeries.coeff_mul_eq, PowerSeries.mul_inv_cancel _ hδ0, PowerSeries.coeff_one]
  have hIbc : Ib.Contains S (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco)⁻¹) :=
    (BSeries.inv?_sound hS hDb hinv hIb').2
  have hMul : (BSeries.mul S Nb Ib).Contains S
      (fun j => PowerSeries.coeff j (chartSer bnb.1 x bco * (chartSer bdb.1 x bco)⁻¹)) :=
    (BSeries.mul_sound hS hNb hIbc).congr (fun j => (BSeries.coeff_mul_eq _ _ j).symm)
  have hShift := BSeries.shift_sound hMul extra
  have hkb : (FBall.mulInt (-(ch.e : Int)) (ch.kap.evalBall S xs)).Contains S
      (((-(ch.e : Int) : Int) : ℂ) * cpt x ch.kap) :=
    FBall.mulInt_sound (-(ch.e : Int)) (cexprEvalBall_sound hS hxs ch.kap)
  have hBbc : (BSeries.scale S (FBall.mulInt (-(ch.e : Int)) (ch.kap.evalBall S xs))
      (BSeries.shift extra (BSeries.mul S Nb Ib))).Contains S (fun j => -bt j) := by
    refine (BSeries.scale_sound hS hkb hShift).congr (fun j => ?_)
    rw [hbtdef]
    simp only [hpp]
    rw [coeff_shift_scale]
    first | (simp; done) | (simp; split_ifs <;> simp)
  have hNblen : Nb.len = K := by
    rw [hNbdef, BSeries.evalBS_len S _ _ Y (fun k => hlq bnb.1 k), hYlen]
  have hDblen : Db.len = K := by
    rw [hDbdef, BSeries.evalBS_len S _ _ Y (fun k => hlq bdb.1 k), hYlen]
  have hIblen : Ib.len = K := by rw [BSeries.inv?_len hIb', hDblen]
  have hlenB : K ≤ (BSeries.scale S (FBall.mulInt (-(ch.e : Int)) (ch.kap.evalBall S xs))
      (BSeries.shift extra (BSeries.mul S Nb Ib))).len := by
    rw [BSeries.len_scale, BSeries.len_shift, BSeries.len_mul, hNblen, hIblen]
    omega
  -- the pointwise integrand identity
  have hGid : ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1,
      f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity =
      (tailRhoD ch.e (1 - (tail.t₁ : ℝ)) t : ℂ) *
        lauG q body τs (tailRho ch.e (1 - (tail.t₁ : ℝ)) t) := by
    intro t ht
    have hρmem := tailRho_mem he0 hsub rfl ht.1 ht.2
    have hρ0 := hρmem.1
    have hτ' : (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hρ0.ne') hτs0
    have hρe : (tailRho ch.e (1 - (tail.t₁ : ℝ)) t) ^ ch.e = (1 - t) / (1 - (tail.t₁ : ℝ)) :=
      Real.rpow_inv_natCast_pow (div_nonneg (by linarith [ht.2]) hsub.le) (by omega)
    have hz' : (l.at x).point t = cpt x ch.a +
        cpt x ch.kap * (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ ch.e := by
      rw [hzleg t, mul_pow, ← Complex.ofReal_pow, hρe]; ring
    have hy' := hlift t ht
    have hτball : (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ∈
        Metric.closedBall (0 : ℂ) Rr := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      calc tailRho ch.e (1 - (tail.t₁ : ℝ)) t * ‖τs‖ ≤ 1 * ‖τs‖ :=
            mul_le_mul_of_nonneg_right hρmem.2 (norm_nonneg _)
        _ ≤ Rr := by linarith
    have hD0 := hbd0 _ hτball
    have hnumV : f.secondDerivative.num.eval x ((l.at x).point t) (s.y t) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ bnb.2 *
          bnb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
            (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)) := by
      rw [hz', hy']
      exact (CurvePoly.blowUp_eval_proved f.secondDerivative.num ch.a ch.kap ch.y0 ch.e ch.k x _ _ hτ').symm
    have hdenV : f.secondDerivative.den.eval x ((l.at x).point t) (s.y t) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ bdb.2 *
          bdb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
            (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)) := by
      rw [hz', hy']
      exact (CurvePoly.blowUp_eval_proved f.secondDerivative.den ch.a ch.kap ch.y0 ch.e ch.k x _ _ hτ').symm
    have hbodyρ : body (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ extra * ((ch.e : ℂ) * cpt x ch.kap) *
          (bnb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
              (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)) /
            bdb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
              (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs))) := by
      show pp.eval _ * (_ / _) = _
      rw [hpev]
    unfold CurveFun.value
    exact tail_integrand (by omega) hnat hsub ht.2 hτs0 hD0 hnumV hdenV hvel hbodyρ
  -- the germ
  have hbrem : ∀ τ : ℂ, ‖τ‖ ≤ Rr / 2 →
      ‖body τ - ∑ i ∈ Finset.range K, bt i * τ ^ i‖ ≤ 2 * (Mq : ℝ) * (‖τ‖ / Rr) ^ K := by
    intro τ hτ
    have h1 := hb'rem τ hτ K
    rw [hbb] at h1
    exact h1
  have hρτ : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ‖(ρ : ℂ) * τs‖ ≤ Rr / 2 := by
    intro ρ h0 h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    calc ρ * ‖τs‖ ≤ 1 * ‖τs‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ Rr / 2 := by linarith
  have hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1) := by
    refine hbc.comp (by fun_prop : Continuous fun ρ : ℝ => (ρ : ℂ) * τs).continuousOn (fun ρ hρ => ?_)
    exact mem_closedBall_zero_iff.mpr (by
      have := hρτ ρ hρ.1 hρ.2
      show ‖(ρ : ℂ) * τs‖ ≤ Rr
      linarith)
  have hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ‖lauRem K bt body τs ρ‖ ≤ (2 * (Mq : ℝ) / Rr ^ K) * (ρ * ‖τs‖) ^ K := by
    intro ρ h0 h1
    have h := hbrem ((ρ : ℂ) * τs) (hρτ ρ h0.le h1)
    have hn : ‖(ρ : ℂ) * τs‖ = ρ * ‖τs‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    rw [hn] at h
    unfold lauRem
    refine h.trans (le_of_eq ?_)
    rw [div_pow]
    ring
  have hrem0nn : (0 : ℝ) ≤ 2 * (Mq : ℝ) / Rr ^ K :=
    div_nonneg (mul_nonneg (by norm_num) hMq0) (pow_nonneg hRpos.le K)
  have hinvC : invTau.Contains S τs⁻¹ := (FBall.inv?_sound hS hτsc hinvTau).2
  have hnT : ‖τs‖ ≤ ((FBall.normUp S tauS : ℚ) : ℝ) := FBall.norm_le_normUp hS hτsc
  have hremQ : (0 : ℚ) ≤ (2 * Mq / Rq ^ K) * FBall.normUp S tauS ^ (K + 1 - q) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hMq0') (pow_nonneg hRq0 _)) (pow_nonneg (hnu _) _)
  have hbound : (2 * (Mq : ℝ) / Rr ^ K) * ‖τs‖ ^ (K + 1 - q) ≤
      (((2 * Mq / Rq ^ K) * FBall.normUp S tauS ^ (K + 1 - q) : ℚ) : ℝ) := by
    push_cast
    rw [hRqR]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnT _) hrem0nn
  have hchord : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      chordPull ch.e (1 - (tail.t₁ : ℝ))
        (fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) ρ =
      -(lauG q body τs ρ) := fun ρ h0 h1 =>
    chordPull_eq_neg_lauG he0 hsub rfl hGid h0 h1
  rw [← hAeq]
  exact represents_of_chart hS hqK hτs0 hremQ (fun j hj => FBall.mul_sound hS (hBbc j (by omega))
    (zpow_ball hS hτsc hinvC q j)) hchord hcont hrem hrem0nn hbound

/-! ## 7. Every integrand of the rows: instances of the closure lemmas -/

/-- the end jet of a lift: `z`, `dz/dρ`, and the pulled-back `F'' dz` (`g2 = d/dρ F'`), `F'`, `F` as functions
of the chart radius, with the germ of each and the end constants `c1 = F'(end)`, `c0 = F(end)`
(`end_limit`/`tail_value_limit`). -/
structure EndJet (S : ℕ) where
  zA : LogLaurent
  zd : LogLaurent
  A2 : LogLaurent
  c1 : FBall
  c0 : FBall
  zf : ℝ → ℂ
  zρ : ℝ → ℂ
  g2 : ℝ → ℂ
  V : ℝ → ℂ
  Φ : ℝ → ℂ
  hz : zA.Represents S zf
  hzd : zd.Represents S zρ
  h2 : A2.Represents S g2
  h2ord : 0 ≤ A2.ord
  hV : A2.PrimitiveOf S g2 V c1
  hΦ : ((A2.primitive c1).mul S zd).PrimitiveOf S (fun ρ => V ρ * zρ ρ) Φ c0
  hΦord : 0 ≤ ((A2.primitive c1).mul S zd).ord

namespace EndJet

variable {S : ℕ} (J : EndJet S)

/-- germ of `F'` -/
def AV : LogLaurent := J.A2.primitive J.c1
/-- germ of `F' dz` -/
def A1 : LogLaurent := J.AV.mul S J.zd
/-- germ of `F` -/
def AΦ : LogLaurent := J.A1.primitive J.c0

theorem represents_V (hS : 0 < S) : J.AV.Represents S J.V :=
  represents_primitive hS J.hV J.h2ord

/-- `F'' dz` -/
theorem represents_F2 : J.A2.Represents S J.g2 := J.h2

/-- `F' dz` -/
theorem represents_F1 (hS : 0 < S) : J.A1.Represents S (fun ρ => J.V ρ * J.zρ ρ) :=
  represents_mul hS (J.represents_V hS) J.hzd

/-- `F` -/
theorem represents_Φ (hS : 0 < S) : J.AΦ.Represents S J.Φ :=
  represents_primitive hS J.hΦ J.hΦord

/-- `F dz` -/
theorem represents_F0 (hS : 0 < S) : (J.AΦ.mul S J.zd).Represents S (fun ρ => J.Φ ρ * J.zρ ρ) :=
  represents_mul hS (J.represents_Φ hS) J.hzd

/-- `z^k F' dz` -/
theorem represents_zpow (hS : 0 < S) (k : ℕ) :
    ((J.zA.pow S k).mul S J.A1).Represents S (fun ρ => J.zf ρ ^ k * (J.V ρ * J.zρ ρ)) :=
  represents_mul hS (represents_pow hS J.hz k) (J.represents_F1 hS)

/-- weighted forms `ω(ρ) F' dz` for any represented weight `ω` (polynomial in `z`, constants, …) -/
theorem represents_weighted (hS : 0 < S) {w : LogLaurent} {ω : ℝ → ℂ} (hw : w.Represents S ω) :
    (w.mul S J.A1).Represents S (fun ρ => ω ρ * (J.V ρ * J.zρ ρ)) :=
  represents_mul hS hw (J.represents_F1 hS)

/-- `F'/F dz = d log F` -/
theorem represents_dlog (hS : 0 < S) {AI : LogLaurent} {m : ℚ} {i0 : ℕ} (hinv : J.AΦ.inv? S m i0 = some AI)
    (hm : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (m : ℝ) * ρ ^ ((i0 : ℤ) - (J.AΦ.q : ℤ)) ≤ ‖J.Φ ρ‖) :
    (J.A1.mul S AI).Represents S (fun ρ => J.V ρ * J.zρ ρ * (J.Φ ρ)⁻¹) :=
  represents_mul hS (J.represents_F1 hS) (represents_inv hS (J.represents_Φ hS) hinv hm)

/-- the finite parts of all of these: the one theorem (`ord ≥ 0` of the germ at hand, checked). -/
theorem finitePart_F1 (hS : 0 < S) (hord : 0 ≤ J.A1.ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {lc : FBall} (hlc : lc.Contains S (Real.log c)) {I : ℝ → ℂ}
    (hI : CutoffIntegral e c I (fun ρ => J.V ρ * J.zρ ρ)) : FPEncl S e lc J.A1 I :=
  finitePart_of_represents hS (J.represents_F1 hS) hord he hc hlc hI

theorem finitePart_F0 (hS : 0 < S) (hord : 0 ≤ (J.AΦ.mul S J.zd).ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {lc : FBall} (hlc : lc.Contains S (Real.log c)) {I : ℝ → ℂ}
    (hI : CutoffIntegral e c I (fun ρ => J.Φ ρ * J.zρ ρ)) : FPEncl S e lc (J.AΦ.mul S J.zd) I :=
  finitePart_of_represents hS (J.represents_F0 hS) hord he hc hlc hI

theorem finitePart_zpow (hS : 0 < S) (k : ℕ) (hord : 0 ≤ ((J.zA.pow S k).mul S J.A1).ord) {e : ℕ} (he : 0 < e)
    {c : ℝ} (hc : 0 < c) {lc : FBall} (hlc : lc.Contains S (Real.log c)) {I : ℝ → ℂ}
    (hI : CutoffIntegral e c I (fun ρ => J.zf ρ ^ k * (J.V ρ * J.zρ ρ))) :
    FPEncl S e lc ((J.zA.pow S k).mul S J.A1) I :=
  finitePart_of_represents hS (J.represents_zpow hS k) hord he hc hlc hI

theorem finitePart_dlog (hS : 0 < S) {AI : LogLaurent} {m : ℚ} {i0 : ℕ} (hinv : J.AΦ.inv? S m i0 = some AI)
    (hm : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (m : ℝ) * ρ ^ ((i0 : ℤ) - (J.AΦ.q : ℤ)) ≤ ‖J.Φ ρ‖)
    (hord : 0 ≤ (J.A1.mul S AI).ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {lc : FBall} (hlc : lc.Contains S (Real.log c)) {I : ℝ → ℂ}
    (hI : CutoffIntegral e c I (fun ρ => J.V ρ * J.zρ ρ * (J.Φ ρ)⁻¹)) :
    FPEncl S e lc (J.A1.mul S AI) I :=
  finitePart_of_represents hS (J.represents_dlog hS hinv hm) hord he hc hlc hI

end EndJet


#print axioms chord_cov
#print axioms start_cov
#print axioms ray_cov
#print axioms finitePart_chord_end
#print axioms finitePart_chord_start
#print axioms finitePart_ray_end
#print axioms chart_integrand_represents
#print axioms EndJet.represents_V
#print axioms EndJet.represents_F2
#print axioms EndJet.represents_Φ
#print axioms EndJet.finitePart_F1
#print axioms EndJet.finitePart_F0
#print axioms EndJet.finitePart_zpow
#print axioms EndJet.finitePart_dlog
#print axioms EndJet.represents_F1
#print axioms EndJet.represents_F0
#print axioms EndJet.represents_zpow
#print axioms EndJet.represents_weighted
#print axioms EndJet.represents_dlog

end CatalanCore.Uniform.Decay.Machine.Eval
