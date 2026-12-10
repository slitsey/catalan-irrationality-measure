module

public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireJet
public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurentBound

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G1-wire, part D: the logarithmic differential `dF / F` at a chart end

`F ≠ 0` on the whole tail is certified by the lower-bound check `lowerBound?` of the germ of `Φ = -F`
(leading term dominance), with leading exponent `i0 ≤ q`, i.e. `F` does not tend to `0` at the end: then `‖F‖ ≥ m`
on the tail and `F'/F dz` is represented by `-(F' dz · Φ⁻¹)`. Where `F → 0` the row abstains (computed).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

def tailLogBall? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n) (f1 f0 : FBall) :
    Option FBall :=
  (tailJet? S st f xs l ch tail zr tauS cert f1).bind fun J => tailLogOfJet? S ch.e J f0

/-- The tail contribution of every differential (abstains with `none`). -/
def tailBall? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n)
    (d : ClosedFormDifferential) (f1 f0 : FBall) : Option FBall :=
  match d with
  | .logarithmicPhaseDerivative => tailLogBall? S st f xs l ch tail zr tauS cert f1 f0
  | _ => tailBallLin? S st f xs l ch tail zr tauS cert d f1 f0

/-- The tail of `dF / F` at a chord end for an ABSTRACT lift `s`, read on the tail window only (`TailWin`). -/
theorem tailLogBall?_sound_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {s : SheetLift} (hw : TailWin S f x l tail s)
    {f1 f0 : FBall} {B : FBall}
    (hB : tailLogBall? S st f (b.toBalls S) l ch tail zr tauS cert f1 f0 = some B)
    (hf1 : f1.Contains S (s.value tail.t₁))
    (hf0 : f0.Contains S (s.phase tail.t₁)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
        (fun ε => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
          f.density x ClosedFormDifferential.logarithmicPhaseDerivative (l.at x) s t) P r L ∧ B.Contains S L) ∧
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, m ≤ ‖s.phase t‖ := by
  unfold tailLogBall? at hB
  obtain ⟨J, hJ, hB⟩ := Option.bind_eq_some_iff.1 hB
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
  have hmem : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, tOf ch.e c ρ ∈ Set.Ico (1 - c) 1 := fun ρ hρ => tOf_mem hc0 hρ
  have hsurj : ∀ t ∈ Set.Ico (1 - c) 1, ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, tOf ch.e c ρ = t := by
    intro t ht
    have hx0 : 0 < (1 - t) / c := div_pos (by linarith [ht.2]) hc0
    have hx1 : (1 - t) / c ≤ 1 := by
      rw [div_le_one hc0]; linarith [ht.1]
    obtain ⟨ρ, hρ, hρe⟩ := exists_radius he hx0 hx1
    refine ⟨ρ, hρ, ?_⟩
    unfold tOf; rw [hρe]; field_simp; ring
  have := tailLogOfJet_sound hS f x (l.at x) s (tOf ch.e c) (fun ρ => c * ch.e * ρ ^ (ch.e - 1)) (1 - c)
    (fun ε => 1 - ε) (Set.Ico (1 - c) 1) c (tailFP_chord hS he hc0) he hA1 hlc
    hv' hph' hmem hsurj hΦc hΦd hT1 hB hf0'
  rw [h1c] at this
  exact this

theorem tailBall?_e_pos {n S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {l : LegSpec n}
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    {d : ClosedFormDifferential} {f1 f0 B : FBall}
    (hB : tailBall? S st f xs l ch tail zr tauS cert d f1 f0 = some B) : 0 < ch.e := by
  cases d with
  | logarithmicPhaseDerivative =>
    unfold tailBall? tailLogBall? at hB
    obtain ⟨J, hJ, -⟩ := Option.bind_eq_some_iff.1 hB
    exact tailJet?_e_pos hJ
  | phase => exact tailBallLin?_e_pos (by simpa [tailBall?] using hB)
  | phaseDerivative => exact tailBallLin?_e_pos (by simpa [tailBall?] using hB)
  | phaseDerivativeMoment k => exact tailBallLin?_e_pos (by simpa [tailBall?] using hB)

/-- The tail contribution of every differential at a chord end, for an ABSTRACT lift `s` read on the tail
window only. -/
theorem tailBall?_sound_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {s : SheetLift} (hw : TailWin S f x l tail s) (d : ClosedFormDifferential)
    {f1 f0 : FBall} {B : FBall}
    (hB : tailBall? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B)
    (hf1 : f1.Contains S (s.value tail.t₁))
    (hf0 : f0.Contains S (s.phase tail.t₁)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
        (fun ε => ∫ t in (tail.t₁ : ℝ)..(1 - ε), f.density x d (l.at x) s t)
        P r L ∧ B.Contains S L) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, m ≤ ‖s.phase t‖) := by
  cases d with
  | logarithmicPhaseDerivative =>
    have := tailLogBall?_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw
      (by simpa [tailBall?] using hB) hf1 hf0
    exact ⟨this.1, fun _ => this.2⟩
  | phase =>
    have := tailBallLin?_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw
      ClosedFormDifferential.phase (by simpa [tailBall?] using hB) hf1 hf0
    exact ⟨this.1, fun h => absurd h (by simp)⟩
  | phaseDerivative =>
    have := tailBallLin?_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw
      ClosedFormDifferential.phaseDerivative (by simpa [tailBall?] using hB) hf1 hf0
    exact ⟨this.1, fun h => absurd h (by simp)⟩
  | phaseDerivativeMoment k =>
    have := tailBallLin?_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw
      (ClosedFormDifferential.phaseDerivativeMoment k) (by simpa [tailBall?] using hB) hf1 hf0
    exact ⟨this.1, fun h => absurd h (by simp)⟩

/-- The anchored form of `tailBall?_sound_win`. -/
theorem tailBall?_sound {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {yg : ℝ → ℂ} (c1 c0 : ℂ) (ctx : TailCtx S f x l tail yg) (d : ClosedFormDifferential)
    {f1 f0 : FBall} {B : FBall}
    (hB : tailBall? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B)
    (hf1 : f1.Contains S ((liftOf f x (l.at x) yg c1 c0).value tail.t₁))
    (hf0 : f0.Contains S ((liftOf f x (l.at x) yg c1 c0).phase tail.t₁)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
        (fun ε => ∫ t in (tail.t₁ : ℝ)..(1 - ε), f.density x d (l.at x) (liftOf f x (l.at x) yg c1 c0) t)
        P r L ∧ B.Contains S L) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, m ≤ ‖(liftOf f x (l.at x) yg c1 c0).phase t‖) :=
  tailBall?_sound_win hS f st b cert hx l tail zr tauS ch htd htube (ctx.win c1 c0) d hB hf1 hf0

end CatalanCore.Uniform.Decay.Machine
