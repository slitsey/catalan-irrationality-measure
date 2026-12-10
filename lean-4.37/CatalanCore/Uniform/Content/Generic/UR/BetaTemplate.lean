module

public import CatalanCore.Uniform.Content.Generic.UR.BetaPoleExpr
public import CatalanCore.Uniform.Content.Generic.UR.MasterFormulaContent

/-! # Beta template: assembly, BT-disc and BT-le

Design §2.4 and §3.  `betaTemplateOf S` binds the seven floors and then chooses: `0` above the pole
(`x > Hdeg`); in the gain window (`x ≤ n`, `2x ≤ n+q-g+h`) `-2n + gain` with the gain read from the
type tree; else minus the pole density.  BT-disc: the discrete value is the law's `betaPureBound`
at the canonical type; BT-le: it is below the valuation (`template_le_valuation`'s inequality).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- `x - Hdeg > 0`. -/
def betaAboveGuard (S : BetaScheme) : Guard :=
  .affine ⟨.physical, betaC (-S.Hdeg), betaC 1, betaC 0⟩ true

/-- `x ≤ n` and `2x ≤ n + q - g + h` (`x ≤ gainCut`). -/
def betaWindowGuard (S : BetaScheme) : Guard :=
  .and (.affine ⟨.physical, betaC S.n, betaC (-1), betaC 0⟩ false)
    (.affine ⟨.physical, betaC (S.n + S.q - S.g + S.h), betaC (-2), betaC 0⟩ false)

/-- The Beta template of a design. -/
def betaTemplateOf (S : BetaScheme) : GExpr :=
  betaBind S
    (.choose (betaAboveGuard S) betaZeroE
      (.choose (betaWindowGuard S)
        (.add (betaAff (-2 * S.n) 0 0) (betaTypeTree S fun d π σ => betaGainExpr S d π σ))
        (.scale (-1) (betaPoleExpr S))))

/-- The template of a point form (`ConstructionType.template`'s shape). -/
def betaTemplate (pf : PointForm) (_u : ℕ) : GExpr :=
  match pf.betaScheme? with
  | some S => betaTemplateOf S
  | none => betaZeroE

theorem betaTemplate_compile (S : BetaScheme) (u : ℕ) :
    betaTemplate S.compile u = betaTemplateOf S := by
  simp [betaTemplate, BetaScheme.compile_betaScheme]

section

variable (S : BetaScheme) {n p : ℕ} (hcov : S.Covers) (hI : S.ScaleOK n) (hp : p.Prime)
  (hp2 : p ≠ 2) (hn : 0 < n)

include hcov hI hp hp2 hn

/-- BT-pole: below the top of the window the pole expression is the finite pole loss. -/
theorem betaPoleExpr_disc (env : List ℤ) (hpH : p ≤ (betaParametersAt S n).H 1) :
    (betaPoleExpr S).discAt env n p = (betaFinitePoleLoss (betaParametersAt S n) p : ℝ) := by
  have hN := (betaScaleOK_iff S n).mp hI
  have hscale := betaFinitePoleLoss_scale S n hcov hN hn hpH
  obtain ⟨-, -, -, hH, -, -, -, -⟩ := betaPar_cast S hcov hI
  have hx : ¬ (((p : ℚ) / n) > S.Hdeg) := by
    intro h
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    rw [gt_iff_lt, lt_div_iff₀ hn'] at h
    have : (p : ℚ) ≤ S.Hdeg * n := by rw [← hH]; exact_mod_cast hpH
    linarith
  have hdens := betaPoleDensity_cast S ((p : ℚ) / n) hx
  have e : (((p : ℚ) / n : ℚ) : ℝ) = (p : ℝ) / n := by push_cast; ring
  rw [e] at hdens
  have h1 : ((betaFinitePoleLoss (betaParametersAt S n) p : ℕ) : ℝ) =
      (n : ℝ) * ((betaPoleDensity S ((p : ℚ) / n) : ℚ) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hscale
    push_cast at this ⊢
    exact this
  rw [betaPoleExpr_hom S env n p hn, h1, hdens]

/-- BT-win: in the gain window the pole loss is `2 n`. -/
theorem betaPole_win (hw : (p : ℚ) ≤ n * betaGainCut S) (hpH : p ≤ (betaParametersAt S n).H 1) :
    (betaFinitePoleLoss (betaParametersAt S n) p : ℝ) = 2 * ((betaParametersAt S n).n 1 : ℝ) := by
  have hN := (betaScaleOK_iff S n).mp hI
  have hscale := betaFinitePoleLoss_scale S n hcov hN hn hpH
  obtain ⟨-, -, -, -, -, -, hnn, -⟩ := betaPar_cast S hcov hI
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (p : ℚ) / n ≤ betaGainCut S := by rw [div_le_iff₀ hn']; linarith
  rw [betaPoleDensity_on_gain S hcov hx] at hscale
  have : ((betaFinitePoleLoss (betaParametersAt S n) p : ℕ) : ℚ) =
      2 * ((betaParametersAt S n).n 1 : ℚ) := by rw [hscale, hnn]; ring
  exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) this

theorem betaAboveGuard_iff (env : List ℤ) :
    (betaAboveGuard S).disc env n p ↔ (betaParametersAt S n).H 1 < p := by
  obtain ⟨-, -, -, hH, -, -, -, -⟩ := betaPar_cast S hcov hI
  have hH' := congrArg (Rat.cast : ℚ → ℝ) hH
  push_cast at hH'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (((betaC (-S.Hdeg)).eval env : ℚ) : ℝ) + (((betaC 1).eval env : ℚ) : ℝ) * ((p : ℝ) / n) +
      (((betaC 0).eval env : ℚ) : ℝ) / n = ((p : ℝ) - (((betaParametersAt S n).H 1 : ℕ) : ℝ)) / n := by
    simp only [betaC, Coeff.eval, ICoeff.eval]
    push_cast
    rw [hH']
    field_simp
    ring
  simp only [betaAboveGuard, Guard.disc, Affine.disc, if_true]
  rw [hv, div_pos_iff_of_pos_right hn', sub_pos]
  exact_mod_cast Iff.rfl

theorem betaWindowGuard_iff (env : List ℤ) :
    (betaWindowGuard S).disc env n p ↔ (p : ℚ) ≤ n * betaGainCut S := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : ((p : ℚ) ≤ n * betaGainCut S) ↔
      ((p : ℝ) ≤ n * min (((S.n + S.q - S.g + S.h : ℚ) : ℝ) / 2) (S.n : ℝ)) := by
    rw [← Rat.cast_le (K := ℝ)]
    unfold betaGainCut
    push_cast
    rfl
  rw [hq, mul_min_of_nonneg _ _ hn'.le, le_min_iff]
  simp only [betaWindowGuard, Guard.disc, Affine.disc, betaC, Coeff.eval, ICoeff.eval, Bool.false_eq_true,
    if_false]
  push_cast
  have z : (0 : ℝ) * 1 / (n : ℝ) = 0 := by simp
  have hpx : (p : ℝ) = ((p : ℝ) / n) * n := by field_simp
  generalize (p : ℝ) / n = x at hpx ⊢
  rw [z]
  generalize ((S.n : ℝ) + S.q - S.g + S.h) = C at *
  generalize (S.n : ℝ) = N at *
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hn'.le h2]
    · nlinarith [mul_nonneg hn'.le h1]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      push_neg at h
      nlinarith [mul_lt_mul_of_pos_left (show N < x by linarith) hn']
    · by_contra h
      push_neg at h
      nlinarith [mul_lt_mul_of_pos_left (show C / 2 < x by linarith) hn']

end

/-- **BT-disc.** On the bulk range the discrete value of the Beta template is the paper law's lower
bound `betaPureBound` at the canonical type of the residues. -/
theorem betaTemplateOf_disc (S : BetaScheme) {n p : ℕ} (hb : betaLawBulk S n p) (hn : 0 < n) :
    (betaTemplateOf S).disc n p =
      ((betaPureBound S n p (BetaOrders.canonical (betaParametersAt S n) p) : ℤ) : ℝ) := by
  obtain ⟨hp, hcov, hM, hI, hp2, hp5, hHp, hg⟩ := hb
  have hab := betaAboveGuard_iff S hcov hI hp hp2 hn (betaEnv (betaParametersAt S n) p)
  have hwin := betaWindowGuard_iff S hcov hI hp hp2 hn (betaEnv (betaParametersAt S n) p)
  unfold GExpr.disc betaTemplateOf
  rw [betaBind_disc S hcov hI hp hp2]
  unfold betaPureBound
  simp only [GExpr.discAt]
  by_cases hH : (betaParametersAt S n).H 1 < p
  · rw [if_pos (hab.mpr hH), if_pos hH]
    simp [betaZeroE_disc]
  · rw [if_neg (fun h => hab.mp h |> hH), if_neg hH]
    have hpH := le_of_not_gt hH
    obtain ⟨-, -, -, -, -, -, hnn, -⟩ := betaPar_cast S hcov hI
    have hnn' : ((betaParametersAt S n).n 1 : ℝ) = S.n * n := by
      have := congrArg (Rat.cast : ℚ → ℝ) hnn
      push_cast at this
      exact this
    by_cases hw : (p : ℚ) ≤ n * betaGainCut S
    · rw [if_pos (hwin.mpr hw), if_pos hw]
      rw [betaTypeTree_disc S hcov hI hp hp2 (fun d π σ => betaGainExpr S d π σ)]
      have hgain : (betaGainExpr S (betaFiniteChiZero (betaParametersAt S n) p + 3).toNat
          (betaFiniteCutOrder (betaParametersAt S n) p)
          (betaPlusOrder fun j => (betaFiniteBounds (betaParametersAt S n) p j : ℚ))).discAt
          (betaEnv (betaParametersAt S n) p) n p =
          ((BetaOrders.canonical (betaParametersAt S n) p).gain : ℝ) :=
        betaGainExpr_disc S hcov hI hp hp2 _ (BetaOrders.canonical (betaParametersAt S n) p)
      rw [hgain, betaAff_disc]
      have hl := betaPole_win S hcov hI hp hp2 hn hw hpH
      push_cast
      rw [hl, max_eq_right (by have := Nat.cast_nonneg (α := ℝ)
                                  ((BetaOrders.canonical (betaParametersAt S n) p).gain); linarith), hnn']
      ring
    · rw [if_neg (fun h => hw (hwin.mp h)), if_neg hw]
      rw [betaPoleExpr_disc S hcov hI hp hp2 hn _ hpH]
      push_cast
      ring

/-- **BT-le** (package (i)). The template is below the valuation of the compiled determinant on the
bulk range: `betaTemplateOf_disc` and the paper law `betaPureBound_le_valuation`. -/
theorem betaTemplate_le_valuation (S : BetaScheme) {n p : ℕ} (hb : betaLawBulk S n p)
    (hn : 0 < n) (u : ℕ) :
    ((((betaTemplate S.compile u).disc n p : ℝ)) : EReal) ≤
      valE (intValQ (betaLawValuation S n p)) := by
  rw [betaTemplate_compile, betaTemplateOf_disc S hb hn]
  have h := betaPureBound_le_valuation S hb (BetaOrders.canonical (betaParametersAt S n) p)
  have h' := valE_int_monotone h
  simpa only [Function.comp_apply, valE_int] using h'

/-- BT-le in the shape of `ConstructionType.template_le_valuation` for `betaLawG`: the guard is
`S.Covers ∧ betaMatched S ∧ 2 * S.g < S.n` (spelled out), the scale `betaDilationStride S * (k+1)`,
`compile := BetaScheme.compile`, the valuation `betaLawValuation`. -/
theorem betaTemplate_le_valuation_scale (S : BetaScheme)
    (_hguard : S.Covers ∧ betaMatched S ∧ 2 * S.g < S.n) (k p : ℕ) (_hp : p.Prime)
    (hb : betaLawBulk S (betaDilationStride S * (k + 1)) p) (u : ℕ) :
    ((((betaTemplate S.compile u).disc (betaDilationStride S * (k + 1)) p : ℝ)) : EReal) ≤
      valE (intValQ (betaLawValuation S (betaDilationStride S * (k + 1)) p)) :=
  betaTemplate_le_valuation S hb (Nat.mul_pos (betaDilationStride_pos S) (Nat.succ_pos k)) u

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaTemplateOf_disc
#print axioms CatalanCore.Uniform.Content.Generic.UR.betaTemplate_le_valuation_scale
