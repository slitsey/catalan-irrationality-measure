module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLogRay

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative, E3: `dF / F` at an end at infinity, from the computed check -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

/-- The facts of the hand-off of a ray end that the statements below use. -/
theorem rayHand_facts {S : ℕ} {n : ℕ} {xs : Fin n → FBall} {κ : ℤ} {tail tailI : TubePiece}
    (hh : rayHand S xs κ tail = some tailI) :
    (0 : ℚ) < 1 / tail.t₀ ∧ (tailI.t₀ : ℝ) < tailI.t₁ ∧ (tailI.t₁ : ℝ) < 1 ∧
      invT (1 / tail.t₀) (tailI.t₁ : ℝ) = (tail.t₁ : ℝ) ∧ (tailI.t₀ : ℝ) = 0 := by
  obtain ⟨h0q, h01q, hI0, hI1⟩ := rayHand_spec hh
  have ht1q : 0 < tail.t₁ := lt_trans h0q h01q
  have hu0 : (0 : ℝ) < 1 - ((tail.t₀ / tail.t₁ : ℚ) : ℝ) := by
    have : (tail.t₀ / tail.t₁ : ℚ) < 1 := (div_lt_one ht1q).2 h01q
    have : ((tail.t₀ / tail.t₁ : ℚ) : ℝ) < 1 := by exact_mod_cast this
    linarith
  have hu1 : (0 : ℝ) < ((tail.t₀ / tail.t₁ : ℚ) : ℝ) := by exact_mod_cast div_pos h0q ht1q
  refine ⟨one_div_pos.2 h0q, ?_, ?_, ?_, ?_⟩
  · rw [hI0, hI1]; push_cast at hu0 ⊢; linarith
  · rw [hI1]; push_cast at hu1 ⊢; linarith
  · rw [hI1]; exact invT_handoff h0q ht1q
  · rw [hI0]; simp

set_option maxHeartbeats 12800000 in
set_option maxHeartbeats 12800000 in
/-- E3. The end at infinity, differential `dF / F`: the finite part of `∫_{T₁}^{1/ε} F'/F dz` is differentiable
in the parameters within the box, for an ABSTRACT family of lifts `s x` read on the tail window `[t₁, ∞)` only
(`RayWin`, with the junction enclosures `f1 ∋ F'(t₁)`, `f0 ∋ F(t₁)` of `s x`). The log hypothesis is the computed
check `tailLogOfJet? ... = some _` of the jet `tailJetRay? ... = some J`; `tail` is the original last piece
`[Ta, T₁]`, `tailI` its hand-off. -/
theorem ray_end_log_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {l : LegSpec n} (hl : l.shape = LegShape.ray)
    {ch : EndChart n} {tail tailI : TubePiece} {zr tauS : FBall}
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (hvalid : ch.valid S st (f.rayInverted l.start l.finish ch.κ) (b.toBalls S) cert tailI zr tauS = true)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y tail.t₁) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (ParamDiff.pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (ParamDiff.pbox b) x)
    {f1 f0 B0 : FBall} {J : TailJet}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hBJ : tailLogOfJet? S ch.e J f0 = some B0)
    (hwin : ∀ x, b.Mem x → RayWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁))
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 / ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t)
      (ParamDiff.pbox b) x₀ := by
  obtain ⟨hw₀, ht01I, ht1I, hinvT, hI0⟩ := rayHand_facts hh
  have hI0q : tailI.t₀ = 0 := (rayHand_spec hh).2.2.1
  obtain ⟨p, m, K, hm, hK, hunif⟩ := tailLogRay_uniform_win hS f st b cert l tail tailI zr tauS ch hh htd htube hJ hBJ
  have hrt : ∀ ρ : ℝ, invT (1 / tail.t₀) (tOf ch.e (1 - (tailI.t₁ : ℝ)) ρ) = rayT ch.e (tail.t₁ : ℝ) ρ := by
    intro ρ
    rw [invT_tOf (w₀ := 1 / tail.t₀) (e := ch.e) rfl ρ, hinvT]
    rfl
  rw [← hinvT]
  refine ray_end_log_core hS f st b l.start l.finish ch.κ hw₀ hl rfl rfl htd hvalid ht01I ht1I htube s hadm
    ?_ ?_ ?_ ?_ p m K (by exact_mod_cast hm) (by exact_mod_cast hK) ?_ ?_ hx₀
  · intro x hx u hu
    obtain ⟨hw, -, -⟩ := hwin x hx
    rw [hI0q, Rat.cast_zero] at hu
    exact rayHand_sound hS (CertifiedParameters.toBalls_contains hS hx) hh hw.hdisc u hu
  · intro x hx
    rw [hinvT]; exact hyt x hx
  · intro x hx
    rw [hinvT]; exact hut x hx
  · intro x hx
    rw [hinvT]; exact hvt x hx
  · intro x hx
    obtain ⟨hw, hf1, hf0⟩ := hwin x hx
    obtain ⟨al, hal⟩ := hunif hx hw hf1 hf0
    refine ⟨al, ?_⟩
    simp only [hrt]
    exact hal
  · intro x hx
    obtain ⟨hw, hf1, hf0⟩ := hwin x hx
    rw [hinvT]
    exact (tailBallRay?_sound_win hS f st b cert hx l tail tailI zr tauS ch hh htd htube hw
      ClosedFormDifferential.logarithmicPhaseDerivative hJ (by simpa [tailBallOfJetAll?] using hBJ) hf1 hf0).1.imp
      (fun P => fun h => h.imp (fun r h' => h'.imp (fun L h'' => h''.1)))

set_option maxHeartbeats 12800000 in
/-- The anchored form of `ray_end_log_win`: the lifts are `liftOf` of the tube data (`RayCtx`). -/
theorem ray_end_log {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {l : LegSpec n} (hl : l.shape = LegShape.ray)
    {ch : EndChart n} {tail tailI : TubePiece} {zr tauS : FBall}
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (hvalid : ch.valid S st (f.rayInverted l.start l.finish ch.κ) (b.toBalls S) cert tailI zr tauS = true)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y tail.t₁) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (ParamDiff.pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (ParamDiff.pbox b) x)
    {f1 f0 B0 : FBall} {J : TailJet}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hBJ : tailLogOfJet? S ch.e J f0 = some B0)
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), RayCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁))
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 / ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t)
      (ParamDiff.pbox b) x₀ :=
  ray_end_log_win hS f st b cert hl hh htd hvalid htube s hadm hyt hut hvt hJ hBJ (RayCtx.win_family b s hlift) hx₀

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.ray_end_log_win
#print axioms CatalanCore.Uniform.Decay.Machine.ray_end_log
