module

public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurent
public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurentSeg
public import CatalanCore.Uniform.Decay.Machine.Eval.CurveSubst
public import CatalanCore.Uniform.Decay.Machine.Eval.RayChart

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset
open LogLaurent
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine

/-! ## Ends at infinity: a ray end is a finite chord end of the inverted curve

The cut-off variable of `Realisation.integral` (`Period.lean`) on a ray is `ε`, the integral being over the leg
parameter `t ∈ [0, ε⁻¹]`: the variable is exactly `ε = 1/T`, `T` the leg parameter (`Leg.point t = start + t·finish`).
The inversion `z = a + d/w` (`CurvePoly.substRay`, `RayChart.lean`) makes `w = 1/T = ε` the real chord coordinate of
the inverted curve, the ray tail the chord `w₀ → 0`, and the chart radius of the chord end `1 - u = c ρ^e`
(`c = 1 - u₁`) gives `T = t₁ ρ^{-e}`, `ε = (1/t₁) ρ^e`: the cut-off relation `ε = c' ρ^e` of `CutoffIntegral`. No
reparametrisation closure is needed. -/

/-- the curve-level reduction of an end at infinity: `z = 1/u`, `y = v u^{-κ}`, so that `P(z, y) = 0` iff the
inverted curve `P.inf κ` vanishes at `(u, v)`. -/
theorem inf_end_branch {n : ℕ} (P : CurvePoly n) (κ : ℤ) (x : Fin n → ℝ) {u v : ℂ} (hu : u ≠ 0) :
    (P.inf κ).eval x u v = 0 ↔ P.eval x u⁻¹ (v * u ^ (-κ)) = 0 := by
  rw [CurvePoly.inf_eval_proved P κ x hu]
  simp [hu]

/-- the same, centred at the start `a` of a ray: `z = a + 1/w`. -/
theorem inf_end_branch_centred {n : ℕ} (P : CurvePoly n) (a : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    (P.substZ a κ).eval x w v = 0 ↔ P.eval x (cpt x a + w⁻¹) (v * w ^ (-κ)) = 0 :=
  CurvePoly.substZ_branch P a κ x hw

/-- the ray, with its own parameter: `z = a + d/w`, `w = 1/t`. -/
theorem inf_end_branch_ray {n : ℕ} (P : CurvePoly n) (a d : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    (P.substRay a d κ).eval x w v = 0 ↔ P.eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ)) = 0 :=
  CurvePoly.substRay_branch P a d κ x hw

/-! ### The ray pull-back is the chord pull-back of the inverted density -/

theorem rayPull_eq_chordPull {w₀ : ℚ} (hw₀ : 0 < w₀) {u₁ : ℝ} (hu₁ : u₁ < 1) (e : ℕ) (G : ℝ → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    rayPull e (invT w₀ u₁) G ρ =
      chordPull e (1 - u₁) (fun u => G (invT w₀ u) * (((w₀ : ℝ) : ℂ) / ((invW w₀ u : ℝ) : ℂ) ^ 2)) ρ := by
  have hw : (0 : ℝ) < w₀ := by exact_mod_cast hw₀
  have hc : (0 : ℝ) < 1 - u₁ := by linarith
  have hT : invT w₀ (1 - (1 - u₁) * ρ ^ e) = invT w₀ u₁ * ρ ^ (-(e : ℤ)) := by
    unfold invT invW
    rw [show 1 - (1 - (1 - u₁) * ρ ^ e) = (1 - u₁) * ρ ^ e by ring, zpow_neg, zpow_natCast]
    field_simp
  have hW : invW w₀ (1 - (1 - u₁) * ρ ^ e) = w₀ * ((1 - u₁) * ρ ^ e) := by
    unfold invW; ring
  unfold rayPull chordPull
  simp only [hT, hW]
  have hρ' : ρ ≠ 0 := hρ.ne'
  have hw' : (w₀ : ℝ) ≠ 0 := hw.ne'
  have hc' : (1 - u₁) ≠ 0 := hc.ne'
  have hcoef : ((e : ℝ) * invT w₀ u₁ * ρ ^ (-(e : ℤ) - 1) : ℝ) =
      (1 - u₁) * e * ρ ^ (e - 1) * ((w₀ : ℝ) / ((w₀ : ℝ) * ((1 - u₁) * ρ ^ e)) ^ 2) := by
    rcases e with _ | k
    · simp
    · have e1 : invT w₀ u₁ = ((w₀ : ℝ) * (1 - u₁))⁻¹ := rfl
      have h2 : ρ ^ (-((k + 1 : ℕ) : ℤ) - 1) = (ρ ^ (k + 2))⁻¹ := by
        rw [show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      rw [e1, h2, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  have h3 := congrArg (fun r : ℝ => (r : ℂ)) hcoef
  push_cast at h3 ⊢
  linear_combination (G (invT w₀ u₁ * ρ ^ (-(e : ℤ)))) * h3

/-! ### From the chart germ of the inverted form to the ray -/

theorem represents_congr_Ioc {S : ℕ} {A : LogLaurent} {f g : ℝ → ℂ} (h : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, f ρ = g ρ)
    (hf : A.Represents S f) : A.Represents S g := by
  obtain ⟨a, ha, h0, hc, hb⟩ := hf
  refine ⟨a, ha, h0, hc.congr (fun ρ hρ => (h ρ hρ).symm), fun ρ hρ => ?_⟩
  rw [← h ρ hρ]
  exact hb ρ hρ

/-- the germ of the chart of an end at infinity represents the pulled-back ray integrand `F'' dz` in the chart
radius: this is `chart_integrand_represents` of the inverted form on the chord `w₀ → 0`, rewritten by
`ray_density_eq` and `rayPull_eq_chordPull`. The tube pieces are those of the INVERTED chord (`tail` in the
chord parameter, `v = y w^κ`). -/
theorem ray_germ_represents {n : ℕ} (f : CurveForm n) (a d : ClosedFormComplexExpr n) (κ : ℤ) {S : ℕ}
    (hS : 0 < S) (st : Settings) (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ}
    (hx : b.Mem x) {w₀ : ℚ} (hw₀ : 0 < w₀) (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch (LegSpec.rayChord w₀) (b.toBalls S) tail zr tauS) {A : LogLaurent}
    (hA : ch.integrandGerm? S st (f.rayInverted a d κ) (b.toBalls S) tail zr tauS cert = some A)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S (f.rayInverted a d κ).poly (b.toBalls S)
      ((LegSpec.rayChord w₀ : LegSpec n).pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioi (invT w₀ tail.t₀)))
    (hs : ∀ T : ℝ, invT w₀ tail.t₀ < T →
      f.poly.eval x (cpt x a + cpt x d * (T : ℂ)) (s.y T) = 0 ∧
      (f.poly.pder .y).eval x (cpt x a + cpt x d * (T : ℂ)) (s.y T) ≠ 0)
    (hdisc : ∀ u ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁,
      tail.disc.Contains S (s.y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ)) :
    A.Represents S (rayPull ch.e (invT w₀ tail.t₁)
      (fun t : ℝ => f.secondDerivative.value x (cpt x a + cpt x d * (t : ℂ)) (s.y t) * cpt x d)) := by
  have hs' := rayLift_hs f a d κ x hw₀ (ht01.trans ht1) s hs
  have hrep := chart_integrand_represents (f.rayInverted a d κ) hS st b cert hx (LegSpec.rayChord w₀) tail zr
    tauS ch htd hA ht01 ht1 htube (rayLift w₀ κ s) (rayLift_cont hw₀ κ (ht01.trans ht1) s hsc)
    hs' (fun u hu => hdisc u hu)
  refine represents_congr_Ioc (fun ρ hρ => ?_) hrep
  have hu1 : (1 : ℝ) - (1 - (tail.t₁ : ℝ)) * ρ ^ ch.e < 1 := by
    have : 0 < (1 - (tail.t₁ : ℝ)) * ρ ^ ch.e := mul_pos (by linarith) (pow_pos hρ.1 _)
    linarith
  rw [rayPull_eq_chordPull hw₀ ht1 ch.e _ hρ.1]
  unfold chordPull
  beta_reduce
  rw [ray_density_eq f a d κ x hw₀ s hu1]

/-! ### The finite part in Period's variable `ε = 1/T` -/

/-- an additive constant shifts the finite part and nothing else. -/
theorem hasFinitePartLogE_add_const {e : ℕ} {I I' : ℝ → ℂ} {Q : List (Polynomial ℂ)} {L : ℂ} (C : ℂ)
    (h : HasFinitePartLogE e I Q L) (hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), I' ε = I ε + C) :
    HasFinitePartLogE e I' Q (L + C) := by
  refine ⟨h.1, ?_⟩
  refine (h.2.add_const C).congr' ?_
  filter_upwards [hI] with ε hε
  rw [hε]; ring

/-- Period's integral on a ray: `∫_{[0, ε⁻¹]} G = ∫_0^{t₁} G + ∫_{t₁}^{1/ε} G` for small `ε`. -/
theorem period_ray_split {G : ℝ → ℂ} {t₁ : ℝ} (ht₁ : 0 < t₁) (hG : ContinuousOn G (Set.Ici t₁))
    (hint : IntervalIntegrable G volume 0 t₁) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ t in Set.Icc (0 : ℝ) ε⁻¹, G t) =
      (∫ t in t₁..(1 / ε), G t) + ∫ t in (0 : ℝ)..t₁, G t := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 / t₁ := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / t₁ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    exact (eventually_mem_nhdsWithin).and h1
  filter_upwards [hev] with ε ⟨hε0, hε1⟩
  have hT : t₁ ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]; rw [lt_div_iff₀ ht₁] at hε1; linarith
  have hint2 : IntervalIntegrable G volume t₁ (1 / ε) := by
    refine ContinuousOn.intervalIntegrable (hG.mono ?_)
    rw [Set.uIcc_of_le hT]
    exact Set.Icc_subset_Ici_self
  have hT0 : (0 : ℝ) ≤ ε⁻¹ := inv_nonneg.mpr hε0.le
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT0, ← one_div, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hint hint2]

/-- THE ray theorem. For a valid chart of the end at infinity (a finite chord chart of the inverted form) whose
germ is `A`, the Period integral `∫_{[0, ε⁻¹]} F'' dz` of the ray (`ε = 1/T`, Period's own cut-off variable) has a
finite part `C + L` in the ramified variable `ε^{1/e}`, `C = ∫_0^{t₁} F'' dz` the part before the hand-off
`t₁ = 1/(w₀(1 - u₁))`, and `L` in the ball of the germ. -/
theorem period_ray_end {n : ℕ} (f : CurveForm n) (a d : ClosedFormComplexExpr n) (κ : ℤ) {S : ℕ}
    (hS : 0 < S) (st : Settings) (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ}
    (hx : b.Mem x) {w₀ : ℚ} (hw₀ : 0 < w₀) (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch (LegSpec.rayChord w₀) (b.toBalls S) tail zr tauS) {A : LogLaurent}
    (hA : ch.integrandGerm? S st (f.rayInverted a d κ) (b.toBalls S) tail zr tauS cert = some A)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S (f.rayInverted a d κ).poly (b.toBalls S)
      ((LegSpec.rayChord w₀ : LegSpec n).pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioi (invT w₀ tail.t₀)))
    (hs : ∀ T : ℝ, invT w₀ tail.t₀ < T →
      f.poly.eval x (cpt x a + cpt x d * (T : ℂ)) (s.y T) = 0 ∧
      (f.poly.pder .y).eval x (cpt x a + cpt x d * (T : ℂ)) (s.y T) ≠ 0)
    (hdisc : ∀ u ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁,
      tail.disc.Contains S (s.y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ))
    (he : 0 < ch.e) (hord : 0 ≤ A.ord) {lc : FBall} (hlc : lc.Contains S (Real.log (1 / invT w₀ tail.t₁)))
    (hGc : ContinuousOn (fun t : ℝ => f.secondDerivative.value x (cpt x a + cpt x d * (t : ℂ)) (s.y t) * cpt x d)
      (Set.Ici (invT w₀ tail.t₁)))
    (hint : IntervalIntegrable
      (fun t : ℝ => f.secondDerivative.value x (cpt x a + cpt x d * (t : ℂ)) (s.y t) * cpt x d) volume 0
      (invT w₀ tail.t₁)) :
    ∃ (Q : List (Polynomial ℂ)) (L : ℂ),
      HasFinitePartLogE ch.e (fun ε : ℝ => ∫ t in Set.Icc (0 : ℝ) ε⁻¹,
          f.secondDerivative.value x (cpt x a + cpt x d * (t : ℂ)) (s.y t) * cpt x d) Q
        (L + ∫ t in (0 : ℝ)..invT w₀ tail.t₁,
          f.secondDerivative.value x (cpt x a + cpt x d * (t : ℂ)) (s.y t) * cpt x d) ∧
      (A.finitePartBall S ch.e lc).Contains S L := by
  have hrep := ray_germ_represents f a d κ hS st b cert hx hw₀ tail zr tauS ch htd hA ht01 ht1 htube s hsc hs hdisc
  have ht₁ : 0 < invT w₀ tail.t₁ := invT_pos hw₀ ht1
  obtain ⟨Q, L, hQ, hL⟩ := finitePart_ray_end hS he ht₁ hGc hrep hord hlc
  exact ⟨Q, L, hasFinitePartLogE_add_const _ hQ (period_ray_split ht₁ hGc hint), hL⟩

end CatalanCore.Uniform.Decay.Machine.Eval
