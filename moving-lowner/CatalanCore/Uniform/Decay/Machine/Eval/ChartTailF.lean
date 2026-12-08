module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTail
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartDeriv
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartByParts
public import CatalanCore.Uniform.Decay.Machine.Eval.RouteLift
public import CatalanCore.Uniform.Decay.Machine.Eval.ReduceLink
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartStart

@[expose] public section

/-!# DF05 tails: T9 with the degree of the principal part (the pole-order check)

`finitePart_chart_deg` is `finitePart_chart` (ChartTail, copied; ChartTail is not edited) with one more
conclusion: when `ch.poleOrder f.secondDerivative ≤ ch.e`, the principal polynomial `P` of the tail integral
has no coefficient of degree `≥ ch.e` (`deg P < poleOrder ≤ e`). This is what the by-parts tails need to make
the boundary term `V(1-ε) U(1-ε) → 0` (`ChartByParts.hasFinitePartE_byParts`, `hdeg`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory intervalIntegral Finset
open Polynomial (X C)

/-- `laurent_finite_part` with the degree of the principal polynomial (`< q`). -/
theorem laurent_finite_part_deg {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {q K : ℕ} (hqK : q ≤ K)
    (b : ℕ → ℂ) {τs : ℂ} (hτ : τs ≠ 0) {rem : ℝ} (hrem0 : 0 ≤ rem) {body : ℂ → ℂ}
    (hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1))
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K b body τs ρ‖ ≤ rem * (ρ * ‖τs‖) ^ K)
    {I : ℝ → ℂ}
    (hI : ∀ ε : ℝ, 0 < ε → ε < c →
      I ε = -∫ ρ in (((ε / c) ^ ((e : ℝ)⁻¹)))..1, lauG q body τs ρ) :
    ∃ (P : Polynomial ℂ) (r L E : ℂ), HasFinitePartE e I P r L ∧ (∀ m, q ≤ m → P.coeff m = 0) ∧ (q = 0 → r = 0) ∧
      L = (lauConst q (lauCoefA q b τs) - ∑ j ∈ Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)
          - (lauLogCoeff q (lauCoefA q b τs) / e) * (Real.log c : ℂ)) + E ∧
      ‖E‖ ≤ rem * ‖τs‖ ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℝ) := by
  obtain ⟨hAi, hAint⟩ := lauA_integral hqK b hτ hcont hrem
  set a := lauCoefA q b τs with ha
  set A := lauA q K b body τs with hA
  have hAc : ContinuousOn A (Set.Ioc 0 1) := by
    have h1 : ContinuousOn (lauR q K b body τs) (Set.Ioc 0 1) := lauR_continuousOn b hτ hcont
    rw [hA]; unfold lauA
    exact (by fun_prop : Continuous fun ρ : ℝ => ∑ j ∈ Ico q K, lauBeta q b τs j * (ρ : ℂ) ^ (j - q)).continuousOn.add h1
  set Φ : ℝ → ℂ := fun δ => ∫ ρ in δ..1, lauG q body τs ρ with hΦdef
  have hΦ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ) = -lauConst q a + ∫ ρ in δ..1, A ρ := by
    intro δ hδ hδ1
    have hcongr : ∫ ρ in δ..1, lauG q body τs ρ =
        ∫ ρ in δ..1, ((∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + A ρ) := by
      refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
      rw [Set.uIcc_of_le hδ1] at hρ
      exact lau_split hqK b body hτ (lt_of_lt_of_le hδ hρ.1)
    simp only [hΦdef]
    rw [hcongr, lau_identity a hAc hδ hδ1, lauPoly_eval]
    ring
  have hlim : Tendsto (fun δ : ℝ => Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ)) (𝓝[>] 0)
      (𝓝 ((∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a)) := by
    have h1 := (lau_tendsto hAi).const_add (-lauConst q a)
    rw [show (-lauConst q a + ∫ ρ in (0 : ℝ)..1, A ρ) = (∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a by ring] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
    exact (hΦ δ hδ.1 hδ.2.le).symm
  have hfp := hasFinitePartE_of_delta he hc (I := I) (Φ := Φ) (lauPoly q a) (lauPoly_coeff_zero q a)
    (-lauLogCoeff q a) _ (fun ε hε0 hεc => hI ε hε0 hεc) hlim
  refine ⟨_, _, _, -∫ ρ in (0 : ℝ)..1, lauR q K b body τs ρ, hfp, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [Polynomial.coeff_neg, Polynomial.comp_C_mul_X_coeff]
    have : (lauPoly q a).coeff m = 0 := by
      unfold lauPoly
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      have : m ≠ j := by have := (Finset.mem_Ico.mp hj).2; omega
      simp [this]
    rw [this]; simp
  · intro hq0
    simp [lauLogCoeff, hq0]
  · rw [hAint]
    ring
  · rw [norm_neg]
    exact lauR_integral_bound hqK b hτ hrem0 hrem


/-- `tail_fp_abstract` with the degree of the principal polynomial (`< q`). -/
theorem tail_fp_abstract_deg {e : ℕ} (he : 0 < e) {t₁ c : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {q K : ℕ}
    (hqK : q ≤ K) (b : ℕ → ℂ) {τs : ℂ} (hτ : τs ≠ 0) {R Mr : ℝ} (hR : 0 < R) (hMr : 0 ≤ Mr)
    (hτR : ‖τs‖ ≤ R / 2) {body : ℂ → ℂ} (hbc : ContinuousOn body (Metric.closedBall 0 R))
    (hbrem : ∀ τ : ℂ, ‖τ‖ ≤ R / 2 →
      ‖body τ - ∑ i ∈ Finset.range K, b i * τ ^ i‖ ≤ 2 * Mr * (‖τ‖ / R) ^ K)
    {G : ℝ → ℂ}
    (hG : ∀ t ∈ Set.Ico t₁ 1, G t = (tailRhoD e c t : ℂ) * lauG q body τs (tailRho e c t)) :
    ∃ (P : Polynomial ℂ) (r L E : ℂ),
      HasFinitePartE e (fun ε : ℝ => ∫ t in t₁..(1 - ε), G t) P r L ∧ (∀ m, q ≤ m → P.coeff m = 0) ∧
      (q = 0 → r = 0) ∧
      L = (lauConst q (lauCoefA q b τs) - ∑ j ∈ Finset.Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)
          - (lauLogCoeff q (lauCoefA q b τs) / e) * (Real.log c : ℂ)) + E ∧
      ‖E‖ ≤ (2 * Mr / R ^ K) * ‖τs‖ ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℝ) := by
  classical
  have hρτ : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ‖(ρ : ℂ) * τs‖ ≤ R / 2 := by
    intro ρ h0 h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    calc ρ * ‖τs‖ ≤ 1 * ‖τs‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ R / 2 := by linarith
  have hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1) := by
    refine hbc.comp (by fun_prop : Continuous fun ρ : ℝ => (ρ : ℂ) * τs).continuousOn (fun ρ hρ => ?_)
    exact mem_closedBall_zero_iff.mpr (by
      have := hρτ ρ hρ.1 hρ.2
      show ‖(ρ : ℂ) * τs‖ ≤ R
      linarith)
  have hg : ContinuousOn (lauG q body τs) (Set.Ioc 0 1) := by
    have hinv : ContinuousOn (fun ρ : ℝ => (((ρ : ℂ) * τs) ^ q)⁻¹) (Set.Ioc 0 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) (fun ρ hρ => ?_)
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hρ.1.ne') hτ)
    have h2 : ContinuousOn (fun ρ : ℝ => τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * body ((ρ : ℂ) * τs))
        (Set.Ioc 0 1) :=
      (continuousOn_const.mul hinv).mul (hcont.mono Set.Ioc_subset_Icc_self)
    exact h2
  have hI : ∀ ε : ℝ, 0 < ε → ε < c →
      (∫ t in t₁..(1 - ε), G t) = -∫ ρ in (((ε / c) ^ ((e : ℝ)⁻¹)))..1, lauG q body τs ρ :=
    fun ε h0 h1 => tail_cov he hc hct hg hG h0 h1
  have hrem0 : 0 ≤ 2 * Mr / R ^ K := div_nonneg (mul_nonneg (by norm_num) hMr) (pow_nonneg hR.le K)
  have hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ‖lauRem K b body τs ρ‖ ≤ (2 * Mr / R ^ K) * (ρ * ‖τs‖) ^ K := by
    intro ρ h0 h1
    have h := hbrem ((ρ : ℂ) * τs) (hρτ ρ h0.le h1)
    have hn : ‖(ρ : ℂ) * τs‖ = ρ * ‖τs‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    rw [hn] at h
    unfold lauRem
    refine h.trans (le_of_eq ?_)
    ring
  obtain ⟨P, r, L, E, hfp, hdeg, hr0, hL, hE⟩ := laurent_finite_part_deg he hc hqK b hτ hrem0 hcont hrem
    (I := fun ε : ℝ => ∫ t in t₁..(1 - ε), G t) (fun ε h0 h1 => hI ε h0 h1)
  exact ⟨P, r, L, E, hfp, hdeg, hr0, hL, hE⟩

/-- T9 with the degree of the principal part (see the module note). -/
theorem finitePart_chart_deg {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) tail zr tauS ch .phaseDerivative cert = some (I, F', F))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1))
    (hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), 0 < ch.e ∧
      HasFinitePartE ch.e (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) P r L ∧
      I.Contains S L ∧
      (∀ m, ch.poleOrder f.secondDerivative ≤ m → P.coeff m = 0) ∧
      (ch.poleOrder f.secondDerivative = 0 → r = 0) := by
  classical
  have hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true := tailEnclosure?_sound hI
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
  -- unfold the enclosure
  have hI' := hI
  unfold tailEnclosure? at hI'
  rw [if_pos hv, hwd, hdiff, hPc] at hI'
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hI'
  obtain ⟨idB, hidB, Ib, hIb, Iball, hIball, invTau, hinvTau, lg, hlg, hIeq, -, -⟩ := hI'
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
  have hkb : (FBall.mulInt (ch.e : Int) (ch.kap.evalBall S xs)).Contains S
      (((ch.e : Int) : ℂ) * cpt x ch.kap) :=
    FBall.mulInt_sound (ch.e : Int) (cexprEvalBall_sound hS hxs ch.kap)
  have hBbc : (BSeries.scale S (FBall.mulInt (ch.e : Int) (ch.kap.evalBall S xs))
      (BSeries.shift extra (BSeries.mul S Nb Ib))).Contains S bt := by
    refine (BSeries.scale_sound hS hkb hShift).congr (fun j => ?_)
    rw [hbtdef]
    simp only [hpp]
    rw [coeff_shift_scale]
    simp
  have hNblen : Nb.len = K := by
    rw [hNbdef, BSeries.evalBS_len S _ _ Y (fun k => hlq bnb.1 k), hYlen]
  have hDblen : Db.len = K := by
    rw [hDbdef, BSeries.evalBS_len S _ _ Y (fun k => hlq bdb.1 k), hYlen]
  have hIblen : Ib.len = K := by rw [BSeries.inv?_len hIb', hDblen]
  have hlenB : K ≤ (BSeries.scale S (FBall.mulInt (ch.e : Int) (ch.kap.evalBall S xs))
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
  -- the finite part
  have hbrem : ∀ τ : ℂ, ‖τ‖ ≤ Rr / 2 →
      ‖body τ - ∑ i ∈ Finset.range K, bt i * τ ^ i‖ ≤ 2 * (Mq : ℝ) * (‖τ‖ / Rr) ^ K := by
    intro τ hτ
    have h1 := hb'rem τ hτ K
    rw [hbb] at h1
    exact h1
  obtain ⟨P, r, L, E, hfp, hdeg, hr0, hL, hE⟩ := tail_fp_abstract_deg he0 hsub rfl hqK bt hτs0 hRpos hMq0 hτsR hbc hbrem
    (G := fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) hGid
  refine ⟨P, r, L, he0, hfp, ?_, ?_, ?_⟩
  rotate_left
  · intro m hm
    refine hdeg m ?_
    have h1 : ch.poleOrder f.secondDerivative = bdb.2 - (bnb.2 + (ch.e - 1)) := by
      simp only [EndChart.poleOrder, EndChart.orders, hdiff]
      rfl
    omega
  · intro hpo
    refine hr0 ?_
    have h1 : ch.poleOrder f.secondDerivative = bdb.2 - (bnb.2 + (ch.e - 1)) := by
      simp only [EndChart.poleOrder, EndChart.orders, hdiff]
      rfl
    omega
  -- the ball formula
  have hlgC : lg.Contains S (Real.log (1 - (tail.t₁ : ℝ)) : ℂ) := by
    have hz1' : ((((1 - tail.t₁ : ℚ).num : ℤ) : ℂ) / (((1 - tail.t₁ : ℚ).den : ℕ) : ℂ)) =
        (((1 - (tail.t₁ : ℝ) : ℝ)) : ℂ) := by
      rw [← Rat.cast_def]
      push_cast
      first | done | ring
    have hc1 := FBall.ofFrac_sound hS (1 - tail.t₁ : ℚ).num (Nat.pos_of_ne_zero (1 - tail.t₁ : ℚ).den_nz)
    rw [hz1'] at hc1
    obtain ⟨-, hlgc⟩ := FBall.log?_sound hS hc1 hlg
    rwa [← Complex.ofReal_log hsub.le] at hlgc
  have hinvC : invTau.Contains S τs⁻¹ := (FBall.inv?_sound hS hτsc hinvTau).2
  have hE' : ‖E‖ ≤ ((tailErrRad S q K Mq Rq (FBall.normUp S tauS) : ℕ) : ℝ) / S := by
    refine hE.trans ?_
    have hrem : (2 * (Mq : ℝ) / Rr ^ K) ≤ ((2 * Mq / Rq ^ K : ℚ) : ℝ) :=
      le_of_eq (by push_cast; rw [hRqR])
    exact tailErrRad_sound hS q K Mq Rq (FBall.normUp S tauS)
      (div_nonneg (mul_nonneg (by norm_num) hMq0) (pow_nonneg hRpos.le K)) (norm_nonneg _) hrem
      (FBall.norm_le_normUp hS hτsc)
  have hsound := tailFPBall_sound hS he0 hqK hlenB hBbc hτsc hinvC hlgC hE'
  rw [← hIeq, hL]
  exact hsound


/-! ## The abstract by-parts tail (curve-free) -/

/-- `∫_{t₁}^{1-ε} V ω` has the finite part `-(V t₁ U t₁) - L'` (principal part `-P'`, log coefficient `-r'`):
`V' = G`, `U' = ω`, `U 1 = 0`, the tail integral `∫ G` has a finite part whose principal polynomial has
degree `< e`, and `∫ G U` has a finite part. The `ω`-integral is the one of the differential. -/
theorem byParts_tail {e : ℕ} (he : 0 < e) {t1 : ℝ} (ht1 : t1 < 1) {V G U ω : ℝ → ℂ}
    (hVc : ContinuousOn V (Set.Ico t1 1)) (hVd : ∀ t ∈ Set.Ioo t1 1, HasDerivAt V (G t) t)
    (hGc : ContinuousOn G (Set.Ico t1 1)) (hU : ∀ t, HasDerivAt U (ω t) t) (hωc : Continuous ω)
    (hU1 : U 1 = 0) {P P' : Polynomial ℂ} {r r' L L' : ℂ}
    (hG : HasFinitePartE e (fun ε : ℝ => ∫ t in t1..(1 - ε), G t) P r L)
    (hdeg : ∀ m, e ≤ m → P.coeff m = 0)
    (hZ : HasFinitePartE e (fun ε : ℝ => ∫ t in t1..(1 - ε), G t * U t) P' r' L') :
    HasFinitePartE e (fun ε : ℝ => ∫ t in t1..(1 - ε), V t * ω t) (-P') (-r') (-(V t1 * U t1) - L') := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t1) (b := 1)).exists_bound_of_continuousOn hωc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t1 ⟨le_rfl, ht1.le⟩)
  refine hasFinitePartE_byParts he hG hdeg hZ (B := fun ε => U (1 - ε)) (V₁ := V t1)
    (K := V t1 * U t1) (C := C) (c := 1 - t1) (by linarith) ?_ ?_
  · intro ε hε
    have hmem : (1 - ε) ∈ Set.Icc t1 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := U) (f' := ω) (s := Set.Icc t1 1)
      (fun x _ => (hU x).hasDerivWithinAt) (fun x hx => hC x hx) (convex_Icc _ _) hmem
      (show (1 : ℝ) ∈ Set.Icc t1 1 from ⟨ht1.le, le_rfl⟩)
    rw [hU1, zero_sub, norm_neg] at h
    simpa [abs_of_pos hε.1, mul_comm] using h
  · intro ε hε
    have hab : t1 ≤ 1 - ε := by linarith [hε.2]
    have hIcc : Set.Icc t1 (1 - ε) ⊆ Set.Ico t1 1 := fun t ht => ⟨ht.1, by linarith [ht.2, hε.1]⟩
    have hGi : IntervalIntegrable G MeasureTheory.volume t1 (1 - ε) :=
      (hGc.mono hIcc).intervalIntegrable_of_Icc hab
    have hωi : IntervalIntegrable ω MeasureTheory.volume t1 (1 - ε) := hωc.intervalIntegrable _ _
    have hVd' : ∀ t ∈ Set.Ioo t1 (1 - ε), HasDerivAt V (G t) t := fun t ht =>
      hVd t ⟨ht.1, by linarith [ht.2, hε.1]⟩
    have h1 := byParts_identity hab (hVc.mono hIcc) hVd' (fun t _ => hU t) hGi hωi
    have h2 : ∫ t in t1..(1 - ε), G t = V (1 - ε) - V t1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hVc.mono hIcc) hVd' hGi
    have h3 : (∫ t in t1..(1 - ε), G t * U t) = ∫ t in t1..(1 - ε), G t * U t := rfl
    show _ = U (1 - ε) * (V t1 + ∫ t in t1..(1 - ε), G t) - V t1 * U t1 - ∫ t in t1..(1 - ε), G t * U t
    rw [h1, h2]
    ring

/-! ## Limits of `F'` and `F` at an end chart (the marked limits of the sign modes)

`ChartTailF` consequences, in the `Tendsto` form that `SignChart.signEnd_concave_sound` / `signEnd_bwd_sound`
take (`lim Re F`, `lim Re (F' vel)` along `𝓝[<] 1`). With `q = ch.poleOrder f.secondDerivative`:
* `q = 0`: `F'` has a limit at the end (`tail_value_limit`);
* `q ≤ e` and the weighted form `(z - a) F''` of pole order `0`: `F` has a limit (`tail_phase_limit`). -/

theorem LegSpec.point_one_of_ne_ray {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) (h : l.shape ≠ LegShape.ray) :
    (l.at x).point 1 = cpt x l.finish := by
  rcases hs : l.shape with _ | _ | _
  · simp [LegSpec.at, Leg.point, hs]
  · exact absurd hs h
  · simp [LegSpec.at, Leg.point, hs]

/-- The form whose second derivative is `W(z) · F''`. -/
def CurveForm.weighted {n : ℕ} (f : CurveForm n) (W : ClosedFormComplexPolynomial n) : CurveForm n :=
  { f with secondDerivative := f.secondDerivative.mulC (CurveFun.ofCFP W) }

/-- The weight `z - a`. -/
def endWeight1 {n : ℕ} (ch : EndChart n) : ClosedFormComplexPolynomial n :=
  ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zVar
    (ClosedFormComplexPolynomial.neg (ClosedFormComplexPolynomial.ofExpr ch.a))

theorem CurveForm.weighted_value {n : ℕ} (f : CurveForm n) (W : ClosedFormComplexPolynomial n)
    (x : Fin n → ℝ) (z y : ℂ) :
    (f.weighted W).secondDerivative.value x z y = f.secondDerivative.value x z y * cpolyAt W x z := by
  simp [CurveForm.weighted, CurveFun.value_mulC, CurveFun.value_ofCFP]

theorem endWeight1_eval {n : ℕ} (ch : EndChart n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (endWeight1 ch) x z = z - cpt x ch.a := by
  simp [endWeight1, cpolyAt_add, cpolyAt_neg, cpolyAt_zVar, cpolyAt_ofExpr, sub_eq_add_neg]

theorem hasFinitePartE_zero_tendsto {e : ℕ} {I : ℝ → ℂ} {P : Polynomial ℂ} {r L : ℂ}
    (h : HasFinitePartE e I P r L) (hP : P = 0) (hr : r = 0) :
    Tendsto I (𝓝[>] 0) (𝓝 L) := by
  have := h.2
  simpa [hP, hr] using this

theorem poly_eq_zero_of_coeff {P : Polynomial ℂ} (h : ∀ m, 0 ≤ m → P.coeff m = 0) : P = 0 :=
  Polynomial.ext fun m => by simpa using h m (Nat.zero_le m)

/-- The data of an admissible lift on the tail `[t₁, 1)`: continuity of `y`, `F'`, the integrand `G`, and the
derivatives. -/
theorem tail_lift_data {n : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n} {s : SheetLift}
    (hadm : f.LiftAdmissible x (l.at x) s) (hsh : l.shape ≠ LegShape.ray) {t1 : ℝ} (h0 : 0 < t1) (ht1 : t1 < 1) :
    ContinuousOn s.y (Set.Ico t1 1) ∧
    (∀ t ∈ Set.Ico t1 1, f.secondDerivative.den.eval x ((l.at x).point t) (s.y t) ≠ 0) ∧
    ContinuousOn (fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity)
      (Set.Ico t1 1) ∧
    (∀ t ∈ Set.Ioo t1 1, HasDerivAt s.value
      (f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) t) ∧
    ContinuousOn s.value (Set.Ico t1 1) ∧ (∀ t ∈ Set.Ioo t1 1, HasDerivAt s.phase (s.value t * (l.at x).velocity) t) ∧
    ContinuousOn s.phase (Set.Ico t1 1) := by
  have hint : (l.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray (l := l.at x) hsh
  obtain ⟨hy, hsheet, hd1, hd2⟩ := hadm
  rw [hint] at hy hsheet hd1 hd2
  have hsub : Set.Ico t1 1 ⊆ Set.Ioo 0 1 := fun t ht => ⟨lt_of_lt_of_le h0 ht.1, ht.2⟩
  have hsub' : Set.Ioo t1 1 ⊆ Set.Ioo 0 1 := fun t ht => ⟨lt_trans h0 ht.1, ht.2⟩
  have hyc := hy.mono hsub
  have hden : ∀ t ∈ Set.Ico t1 1, f.secondDerivative.den.eval x ((l.at x).point t) (s.y t) ≠ 0 :=
    fun t ht => (hsheet t (hsub ht)).2.2.2
  refine ⟨hyc, hden, curveFun_legG_continuousOn f.secondDerivative x (l.at x) hyc hden,
    fun t ht => hd1 t (hsub' ht), ?_, fun t ht => hd2 t (hsub' ht), ?_⟩
  · intro t ht; exact (hd1 t (hsub ht)).continuousAt.continuousWithinAt
  · intro t ht; exact (hd2 t (hsub ht)).continuousAt.continuousWithinAt

/-- FTC on the tail: `V(1-ε) = V(t₁) + ∫_{t₁}^{1-ε} G`. -/
theorem tail_ftc {V G : ℝ → ℂ} {t1 : ℝ} (ht1 : t1 < 1) (hVc : ContinuousOn V (Set.Ico t1 1))
    (hVd : ∀ t ∈ Set.Ioo t1 1, HasDerivAt V (G t) t) (hGc : ContinuousOn G (Set.Ico t1 1))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 - t1) :
    V (1 - ε) = V t1 + ∫ t in t1..(1 - ε), G t := by
  have hab : t1 ≤ 1 - ε := by linarith
  have hIcc : Set.Icc t1 (1 - ε) ⊆ Set.Ico t1 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hGi : IntervalIntegrable G MeasureTheory.volume t1 (1 - ε) :=
    (hGc.mono hIcc).intervalIntegrable_of_Icc hab
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hVc.mono hIcc)
    (fun t ht => hVd t ⟨ht.1, by linarith [ht.2]⟩) hGi
  rw [this]; ring

theorem tendsto_one_sub_nhdsLT_nhdsGT : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.2 ht

/-- `F'` has a limit at an end chart whose integrand has pole order `0`. -/
theorem tail_value_limit {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) tail zr tauS ch .phaseDerivative cert = some (I, F', F))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1) (h0 : 0 ≤ (tail.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t))
    (hq : ch.poleOrder f.secondDerivative = 0) :
    ∃ L1 : ℂ, Tendsto s.value (𝓝[<] 1) (𝓝 L1) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨-, -, hsh, -⟩ := EndChart.tauStar?_sound hS hxs htd.2
  have hpos : (0 : ℝ) < tail.t₁ := lt_of_le_of_lt h0 ht01
  obtain ⟨hyc, hden, hGc, hVd, hVc, -, -⟩ := tail_lift_data hadm hsh hpos ht1
  have hint : (l.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray (l := l.at x) hsh
  have hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1) :=
    hadm.1.mono (by rw [hint]; exact fun t ht => ⟨lt_of_le_of_lt h0 ht.1, ht.2⟩)
  have hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0 := fun t ht => by
    have := hadm.2.1 t (by rw [hint]; exact ⟨lt_of_le_of_lt h0 ht.1, ht.2⟩)
    exact ⟨this.1, this.2.1⟩
  obtain ⟨P, r, L, he, hfp, -, hdeg, hr⟩ :=
    finitePart_chart_deg f hS st b cert hx l tail zr tauS ch htd hI ht01 ht1 htube s hsc hs hdisc
  have hP := poly_eq_zero_of_coeff fun m hm => hdeg m (by omega)
  have hlim := hasFinitePartE_zero_tendsto hfp hP (hr hq)
  refine ⟨s.value (tail.t₁ : ℝ) + L, ?_⟩
  have h2 := (hlim.const_add (s.value (tail.t₁ : ℝ))).comp tendsto_one_sub_nhdsLT_nhdsGT
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht1] with t ht
  have := tail_ftc ht1 hVc hVd hGc (ε := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])
  simp only [Function.comp, sub_sub_cancel] at this ⊢
  rw [this]

/-- `F` has a limit at an end chart: the pole order of `F''` is `≤ e` and the weighted integrand `(z - a) F''`
has pole order `0` (`F(1-ε) = F(t₁) + ∫ F' dz`, and `∫ F' dz` converges by parts). -/
theorem tail_phase_limit {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert cert1 : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F I1 F1' F1 : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) tail zr tauS ch .phaseDerivative cert = some (I, F', F))
    (hI1 : tailEnclosure? S st (f.weighted (endWeight1 ch)) (b.toBalls S) tail zr tauS ch .phaseDerivative cert1 =
      some (I1, F1', F1))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1) (h0 : 0 ≤ (tail.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t))
    (hq : ch.poleOrder f.secondDerivative ≤ ch.e)
    (hq1 : ch.poleOrder (f.weighted (endWeight1 ch)).secondDerivative = 0) :
    ∃ L : ℂ, Tendsto s.phase (𝓝[<] 1) (𝓝 L) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨-, -, hsh, hfin, -⟩ := EndChart.tauStar?_sound hS hxs htd.2
  have hpos : (0 : ℝ) < tail.t₁ := lt_of_le_of_lt h0 ht01
  obtain ⟨hyc, hden, hGc, hVd, hVc, hPd, hPc⟩ := tail_lift_data hadm hsh hpos ht1
  have hint : (l.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray (l := l.at x) hsh
  have hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1) :=
    hadm.1.mono (by rw [hint]; exact fun t ht => ⟨lt_of_le_of_lt h0 ht.1, ht.2⟩)
  have hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0 := fun t ht => by
    have := hadm.2.1 t (by rw [hint]; exact ⟨lt_of_le_of_lt h0 ht.1, ht.2⟩)
    exact ⟨this.1, this.2.1⟩
  obtain ⟨P, r, L, he, hfp, -, hdeg, hr⟩ :=
    finitePart_chart_deg f hS st b cert hx l tail zr tauS ch htd hI ht01 ht1 htube s hsc hs hdisc
  obtain ⟨P', r', L', -, hfp', -, hdeg', hr'⟩ :=
    finitePart_chart_deg (f.weighted (endWeight1 ch)) hS st b cert1 hx l tail zr tauS ch htd hI1 ht01 ht1
      htube s hsc hs hdisc
  have hP' := poly_eq_zero_of_coeff fun m hm => hdeg' m (by omega)
  have hZ : HasFinitePartE ch.e (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      (f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) *
        ((l.at x).point t - cpt x ch.a)) P' r' L' := by
    have : (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        (f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) *
          ((l.at x).point t - cpt x ch.a)) = fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        (f.weighted (endWeight1 ch)).secondDerivative.value x ((l.at x).point t) (s.y t) *
          (l.at x).velocity := by
      funext ε
      congr 1
      funext t
      rw [CurveForm.weighted_value, endWeight1_eval]
      ring
    rw [this]; exact hfp'
  have hU : ∀ t, HasDerivAt (fun t => (l.at x).point t - cpt x ch.a) (l.at x).velocity t := fun t =>
    (legPoint_hasDerivAt (l.at x) t).sub_const _
  have hU1 : (l.at x).point 1 - cpt x ch.a = 0 := by
    rw [LegSpec.point_one_of_ne_ray l x hsh, hfin]; ring
  have hIV := byParts_tail he ht1 (V := s.value) (U := fun t => (l.at x).point t - cpt x ch.a)
    (ω := fun _ => (l.at x).velocity) hVc hVd hGc hU continuous_const hU1 hfp
    (fun m hm => hdeg m (by omega)) hZ
  have hlim := hasFinitePartE_zero_tendsto hIV (by rw [hP', neg_zero]) (by rw [hr' hq1, neg_zero])
  refine ⟨s.phase (tail.t₁ : ℝ) + (-(s.value (tail.t₁ : ℝ) * ((l.at x).point (tail.t₁ : ℝ) - cpt x ch.a)) - L'), ?_⟩
  have h2 := (hlim.const_add (s.phase (tail.t₁ : ℝ))).comp tendsto_one_sub_nhdsLT_nhdsGT
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht1] with t ht
  have := tail_ftc (V := s.phase) (G := fun t => s.value t * (l.at x).velocity) ht1 hPc hPd
    (hVc.mul continuousOn_const) (ε := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])
  simp only [Function.comp, sub_sub_cancel] at this ⊢
  rw [this]

/-! ### The marked limits in the form of the sign modes (`SignChart`)

End charts, `𝓝[<] 1`: the hypotheses `hlim`, `hlim1` of `signEnd_concave_sound` / `signEnd_bwd_sound`.
Start charts, `𝓝[>] 0`: those of `signStart_concave_sound` / `signStart_bwd_sound` (by reflection). Only
the EXISTENCE of the real limits is proved; their signs are the sign modes' own hypotheses. -/

theorem endFp_limit_re {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) tail zr tauS ch .phaseDerivative cert = some (I, F', F))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1) (h0 : 0 ≤ (tail.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t))
    (hq : ch.poleOrder f.secondDerivative = 0) :
    ∃ L1 : ℝ, Tendsto (fun t => (s.value t * (l.at x).velocity).re) (𝓝[<] 1) (𝓝 L1) := by
  obtain ⟨L, hL⟩ := tail_value_limit f hS st b cert hx l tail zr tauS ch htd hI ht01 ht1 h0 htube s hadm hdisc hq
  exact ⟨(L * (l.at x).velocity).re, (Complex.continuous_re.tendsto _).comp (hL.mul_const _)⟩

theorem endPhase_limit_re {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert cert1 : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F I1 F1' F1 : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) tail zr tauS ch .phaseDerivative cert = some (I, F', F))
    (hI1 : tailEnclosure? S st (f.weighted (endWeight1 ch)) (b.toBalls S) tail zr tauS ch .phaseDerivative cert1 =
      some (I1, F1', F1))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1) (h0 : 0 ≤ (tail.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t))
    (hq : ch.poleOrder f.secondDerivative ≤ ch.e)
    (hq1 : ch.poleOrder (f.weighted (endWeight1 ch)).secondDerivative = 0) :
    ∃ L : ℝ, Tendsto (fun t => (s.phase t).re) (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨L, hL⟩ := tail_phase_limit f hS st b cert cert1 hx l tail zr tauS ch htd hI hI1 ht01 ht1 h0 htube s hadm
    hdisc hq hq1
  exact ⟨L.re, (Complex.continuous_re.tendsto _).comp hL⟩

/-- Reflection of an admissible lift across a non-ray leg (`chord` or `bank`). -/
theorem CurveForm.liftAdmissible_reflect' {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) {sh : LegShape}
    (hsh : sh ≠ LegShape.ray) (A B : ℂ) (s : SheetLift) (h : f.LiftAdmissible x ⟨sh, B, A⟩ s) :
    f.LiftAdmissible x ⟨sh, A, B⟩ ⟨fun v => s.y (1 - v), fun v => s.value (1 - v), fun v => s.phase (1 - v)⟩ := by
  have hvel : ∀ A B : ℂ, Leg.velocity ⟨sh, A, B⟩ = B - A := by
    intro A B; cases sh <;> simp [Leg.velocity] at hsh ⊢
  have hp : ∀ v : ℝ, Leg.point ⟨sh, A, B⟩ v = Leg.point ⟨sh, B, A⟩ (1 - v) := by
    intro v
    show Leg.point _ v = _
    rw [Leg.point_eq, Leg.point_eq, hvel, hvel]
    simp only []
    push_cast; ring
  have hv : Leg.velocity ⟨sh, A, B⟩ = -Leg.velocity ⟨sh, B, A⟩ := by
    rw [hvel, hvel]; ring
  have hi : (⟨sh, A, B⟩ : Leg).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray hsh
  have hi' : (⟨sh, B, A⟩ : Leg).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray hsh
  have hmem : ∀ v ∈ Set.Ioo (0 : ℝ) 1, 1 - v ∈ Set.Ioo (0 : ℝ) 1 := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  obtain ⟨c1, c2, c3, c4⟩ := h
  rw [hi'] at c1 c2 c3 c4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi]; exact c1.comp (continuous_const.sub continuous_id).continuousOn hmem
  · intro v hvm
    rw [hi] at hvm
    show f.poly.eval x _ (s.y (1 - v)) = 0 ∧ (f.poly.pder .y).eval x _ (s.y (1 - v)) ≠ 0 ∧
      cpolyAt f.poly.lead x _ ≠ 0 ∧ f.secondDerivative.den.eval x _ (s.y (1 - v)) ≠ 0
    rw [hp]; exact c2 _ (hmem v hvm)
  · intro v hvm
    rw [hi] at hvm
    have h1 := c3 (1 - v) (hmem v hvm)
    have h' := HasDerivAt.comp_const_sub 1 v h1
    refine h'.congr_deriv ?_
    show _ = f.secondDerivative.value x (Leg.point ⟨sh, A, B⟩ v) (s.y (1 - v)) * Leg.velocity ⟨sh, A, B⟩
    rw [hp, hv]; ring
  · intro v hvm
    rw [hi] at hvm
    have h1 := c4 (1 - v) (hmem v hvm)
    have h' := HasDerivAt.comp_const_sub 1 v h1
    refine h'.congr_deriv ?_
    show _ = s.value (1 - v) * Leg.velocity ⟨sh, A, B⟩
    rw [hv]; ring

/-- The reflected lift of a leg: an admissible lift of `l.rev`. -/
def SheetLift.refl (s : SheetLift) : SheetLift :=
  ⟨fun v => s.y (1 - v), fun v => s.value (1 - v), fun v => s.phase (1 - v)⟩

theorem CurveForm.liftAdmissible_refl {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : LegSpec n)
    (hsh : l.shape ≠ LegShape.ray) (s : SheetLift) (h : f.LiftAdmissible x (l.at x) s) :
    f.LiftAdmissible x ((l.rev).at x) s.refl :=
  CurveForm.liftAdmissible_reflect' f x hsh (cpt x l.finish) (cpt x l.start) s h

/-- The start-chart hypotheses of `signStart_*`, reflected to the end theorems. -/
theorem start_reflect_data {n : ℕ} (f : CurveForm n) {S : ℕ} {x : Fin n → ℝ} {l : LegSpec n} {head : TubePiece}
    (hsh : l.shape ≠ LegShape.ray) (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (s : SheetLift)
    (hadm : f.LiftAdmissible x (l.at x) s) (hh1 : (head.t₁ : ℝ) ≤ 1)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t)) :
    f.LiftAdmissible x ((l.rev).at x) s.refl ∧
    (∀ u ∈ Set.Ioo ((head.rev.t₀ : ℚ) : ℝ) (head.rev.t₁ : ℚ), head.rev.disc.Contains S (s.refl.y u)) ∧
    (head.rev.t₀ : ℝ) < head.rev.t₁ ∧ (head.rev.t₁ : ℝ) < 1 ∧ 0 ≤ (head.rev.t₀ : ℝ) := by
  have hint : (l.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray (l := l.at x) hsh
  have hsc : ContinuousOn s.y (Set.Ioo 0 (head.t₁ : ℝ)) :=
    hadm.1.mono (by rw [hint]; exact fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hh1⟩)
  have hs : ∀ t ∈ Set.Ioo (0 : ℝ) head.t₁, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0 := fun t ht => by
    have := hadm.2.1 t (by rw [hint]; exact ⟨ht.1, lt_of_lt_of_le ht.2 hh1⟩)
    exact ⟨this.1, this.2.1⟩
  obtain ⟨-, -, hd'⟩ := startHyps f (S := S) (x := x) hsh hh01 s hsc hs hdisc
  refine ⟨f.liftAdmissible_refl x l hsh s hadm, hd', ?_, ?_, ?_⟩ <;> simp only [TubePiece.rev] <;> push_cast <;> linarith

theorem startFp_limit_re {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS) {I F' F : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) head.rev zr tauS ch .phaseDerivative cert = some (I, F', F))
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (hh1 : (head.t₁ : ℝ) ≤ 1)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (s : SheetLift) (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t))
    (hq : ch.poleOrder f.secondDerivative = 0) :
    ∃ L1 : ℝ, Tendsto (fun t => (s.value t * (l.at x).velocity).re) (𝓝[>] 0) (𝓝 L1) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  obtain ⟨hadm', hd', h1, h2, h3⟩ := start_reflect_data f (S := S) hsh hh01 hh0 s hadm hh1 hdisc
  obtain ⟨L1, hL⟩ := endFp_limit_re f hS st b cert hx l.rev head.rev zr tauS ch htd hI h1 h2 h3 htube s.refl hadm' hd' hq
  refine ⟨-L1, ?_⟩
  have := (hL.comp tendsto_one_sub_nhdsGT).neg
  refine this.congr (fun t => ?_)
  simp [SheetLift.refl, LegSpec.rev_velocity hsh]

theorem startPhase_limit_re {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert cert1 : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS) {I F' F I1 F1' F1 : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) head.rev zr tauS ch .phaseDerivative cert = some (I, F', F))
    (hI1 : tailEnclosure? S st (f.weighted (endWeight1 ch)) (b.toBalls S) head.rev zr tauS ch .phaseDerivative
      cert1 = some (I1, F1', F1))
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (hh1 : (head.t₁ : ℝ) ≤ 1)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (s : SheetLift) (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t))
    (hq : ch.poleOrder f.secondDerivative ≤ ch.e)
    (hq1 : ch.poleOrder (f.weighted (endWeight1 ch)).secondDerivative = 0) :
    ∃ L : ℝ, Tendsto (fun t => (s.phase t).re) (𝓝[>] 0) (𝓝 L) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  obtain ⟨hadm', hd', h1, h2, h3⟩ := start_reflect_data f (S := S) hsh hh01 hh0 s hadm hh1 hdisc
  obtain ⟨L, hL⟩ := endPhase_limit_re f hS st b cert cert1 hx l.rev head.rev zr tauS ch htd hI hI1 h1 h2 h3 htube
    s.refl hadm' hd' hq hq1
  refine ⟨L, ?_⟩
  have := hL.comp tendsto_one_sub_nhdsGT
  refine this.congr (fun t => ?_)
  simp [SheetLift.refl]

/-- THE by-parts tail of `F' dz` (differential `.phaseDerivative`) at an end chart: the finite part of
`∫_{t₁}^{1-ε} F' dz` is `-(F'(t₁) (z(t₁) - a)) - L'`, where `L'` is the finite part of the weighted integral
`∫ (z - a) F'' dz`, enclosed by `tailEnclosure?` of the weighted form. Needs the pole order of `F''` to be `≤ e`
(so the boundary term `F'(1-ε)(z(1-ε) - a)` vanishes). -/
theorem tail_fp_phaseDerivative {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert cert1 : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F I1 F1' F1 : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) tail zr tauS ch .phaseDerivative cert = some (I, F', F))
    (hI1 : tailEnclosure? S st (f.weighted (endWeight1 ch)) (b.toBalls S) tail zr tauS ch .phaseDerivative cert1 =
      some (I1, F1', F1))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1) (h0 : 0 ≤ (tail.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t))
    (hq : ch.poleOrder f.secondDerivative ≤ ch.e) :
    ∃ L' : ℂ, I1.Contains S L' ∧
      finitePart (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), s.value t * (l.at x).velocity) =
        -(s.value (tail.t₁ : ℝ) * ((l.at x).point (tail.t₁ : ℝ) - cpt x ch.a)) - L' := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨-, -, hsh, hfin, -⟩ := EndChart.tauStar?_sound hS hxs htd.2
  have hpos : (0 : ℝ) < tail.t₁ := lt_of_le_of_lt h0 ht01
  obtain ⟨hyc, hden, hGc, hVd, hVc, hPd, hPc⟩ := tail_lift_data hadm hsh hpos ht1
  have hint : (l.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray (l := l.at x) hsh
  have hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1) :=
    hadm.1.mono (by rw [hint]; exact fun t ht => ⟨lt_of_le_of_lt h0 ht.1, ht.2⟩)
  have hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0 := fun t ht => by
    have := hadm.2.1 t (by rw [hint]; exact ⟨lt_of_le_of_lt h0 ht.1, ht.2⟩)
    exact ⟨this.1, this.2.1⟩
  obtain ⟨P, r, L, he, hfp, -, hdeg, hr⟩ :=
    finitePart_chart_deg f hS st b cert hx l tail zr tauS ch htd hI ht01 ht1 htube s hsc hs hdisc
  obtain ⟨P', r', L', -, hfp', hL', hdeg', hr'⟩ :=
    finitePart_chart_deg (f.weighted (endWeight1 ch)) hS st b cert1 hx l tail zr tauS ch htd hI1 ht01 ht1
      htube s hsc hs hdisc
  have hZ : HasFinitePartE ch.e (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      (f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) *
        ((l.at x).point t - cpt x ch.a)) P' r' L' := by
    have : (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        (f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) *
          ((l.at x).point t - cpt x ch.a)) = fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        (f.weighted (endWeight1 ch)).secondDerivative.value x ((l.at x).point t) (s.y t) *
          (l.at x).velocity := by
      funext ε
      congr 1
      funext t
      rw [CurveForm.weighted_value, endWeight1_eval]
      ring
    rw [this]; exact hfp'
  have hU : ∀ t, HasDerivAt (fun t => (l.at x).point t - cpt x ch.a) (l.at x).velocity t := fun t =>
    (legPoint_hasDerivAt (l.at x) t).sub_const _
  have hU1 : (l.at x).point 1 - cpt x ch.a = 0 := by
    rw [LegSpec.point_one_of_ne_ray l x hsh, hfin]; ring
  have hIV := byParts_tail he ht1 (V := s.value) (U := fun t => (l.at x).point t - cpt x ch.a)
    (ω := fun _ => (l.at x).velocity) hVc hVd hGc hU continuous_const hU1 hfp
    (fun m hm => hdeg m (by omega)) hZ
  have hF := finitePart_eqE he hIV
  refine ⟨L', hL', ?_⟩
  simpa using hF

#print axioms finitePart_chart_deg
#print axioms byParts_tail
#print axioms tail_fp_phaseDerivative
#print axioms endFp_limit_re
#print axioms endPhase_limit_re
#print axioms startFp_limit_re
#print axioms startPhase_limit_re

end CatalanCore.Uniform.Decay.Machine
