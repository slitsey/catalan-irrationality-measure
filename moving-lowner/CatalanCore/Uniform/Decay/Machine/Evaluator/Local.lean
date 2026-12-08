module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Defs
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.Movement
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.Piece
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.Start

@[expose] public section

set_option linter.style.longLine false

/-! # The evaluator: numerical tests that make one piece, and the start, correct -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Set

variable {n : ℕ}

theorem hasDerivAt_polyVal (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (w : ℂ) :
    HasDerivAt (polyVal p x t) (polyVal (derivY p) x t w) w := by
  exact LocalProof.derivative p x t w

theorem norm_polyVal_le (p : List (Term n)) {x X : Fin n → ℝ} {t T W : ℝ} {w : ℂ} (hx : ∀ k, |x k| ≤ X k) (ht : |t| ≤ T) (hw : ‖w‖ ≤ W) :
    ‖polyVal p x t w‖ ≤ absVal p X T W := by
  exact LocalProof.bound p hx ht hw

/-- How far a polynomial moves when its arguments move. -/
theorem norm_polyVal_sub_le (p : List (Term n)) {x x' X dX : Fin n → ℝ} {t t' T dT W dW : ℝ} {w w' : ℂ} (hx : ∀ k, |x k| ≤ X k)
    (hx' : ∀ k, |x' k - x k| ≤ dX k) (ht : |t| ≤ T) (ht' : |t' - t| ≤ dT) (hw : ‖w‖ ≤ W) (hw' : ‖w' - w‖ ≤ dW) :
    ‖polyVal p x' t' w' - polyVal p x t w‖ ≤ absVal p (X + dX) (T + dT) (W + dW) - absVal p X T W := by
  exact LocalProof.movement p hx hx' ht ht' hw hw'

namespace CurveIntegral

variable {A : CurveIntegral n} {lo hi : Fin n → ℚ}

/-- A piece is correct if, at one point `xd` of the box, `Φ` almost solves `P = 0`, `q` almost inverts `P_y`, `G` almost equals
`num / den`, and the box is small. -/
theorem pieceOK {a b r ρ ε εR εE κ W WG : ℝ} {xd wd : Fin n → ℝ} {Φ G : ℝ → ℂ} {q : ℂ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hbox : ∀ x, InBox lo hi x → ∀ k, |x k - xd k| ≤ wd k) (hΦ : ContinuousOn Φ (uIcc a b)) (hG : IntervalIntegrable G volume a b)
    (hρ : 0 ≤ ρ) (hρr : ρ < r) (hW : ∀ t ∈ uIcc a b, ‖Φ t‖ ≤ W) (hWG : ∀ t ∈ uIcc a b, ‖G t‖ ≤ WG)
    (hslope : ∀ t ∈ uIcc a b, ‖1 - q * polyVal (derivY A.P) xd t (Φ t)‖ ≤ 1 / 16)
    (hslope' : ‖q‖ * (absVal (derivY A.P) (|xd| + wd) 1 (W + r) - absVal (derivY A.P) |xd| 1 W) ≤ 1 / 16)
    (hres : ∀ t ∈ uIcc a b, ‖polyVal A.P xd t (Φ t)‖ ≤ εR)
    (hres' : 8 / 7 * ‖q‖ * (εR + (absVal A.P (|xd| + wd) 1 W - absVal A.P |xd| 1 W)) ≤ ρ)
    (hE : ∀ t ∈ uIcc a b, ‖polyVal A.num xd t (Φ t) - G t * polyVal A.den xd t (Φ t)‖ ≤ εE)
    (hκ : ∀ t ∈ uIcc a b, κ ≤ ‖polyVal A.den xd t (Φ t)‖) (hκ' : absVal A.den (|xd| + wd) 1 (W + ρ) - absVal A.den |xd| 1 W < κ)
    (hε : εE + (absVal A.num (|xd| + wd) 1 (W + ρ) - absVal A.num |xd| 1 W) +
        WG * (absVal A.den (|xd| + wd) 1 (W + ρ) - absVal A.den |xd| 1 W) ≤
      ε * (κ - (absVal A.den (|xd| + wd) 1 (W + ρ) - absVal A.den |xd| 1 W))) :
    A.PieceOK lo hi a b Φ G r ρ ε := by
  exact local_piece_correct ha hb hbox hΦ hG hρ hρr hW hWG hslope hslope' hres hres' hE hκ hκ' hε

/-- The start is correct if Newton's test finds a root near `c`, and no other root is as near to `y₀`. -/
theorem startOK {r ρ R : ℝ} {xd wd : Fin n → ℝ} {c q : ℂ} (hbox : ∀ x, InBox lo hi x → ∀ k, |x k - xd k| ≤ wd k) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hslope : ‖1 - q * polyVal (derivY A.P) xd (1 / 2) c‖ ≤ 1 / 16)
    (hslope' : ‖q‖ * (absVal (derivY A.P) (|xd| + wd) 1 (‖c‖ + r) - absVal (derivY A.P) |xd| 1 ‖c‖) ≤ 1 / 16)
    (hres : 8 / 7 * ‖q‖ * (‖polyVal A.P xd (1 / 2) c‖ + (absVal A.P (|xd| + wd) 1 ‖c‖ - absVal A.P |xd| 1 ‖c‖)) ≤ ρ)
    (hR : ‖c - ⟨A.y₀.1, A.y₀.2⟩‖ + ρ ≤ R)
    (hfar : ∀ x, InBox lo hi x → ∀ w, polyVal A.P x (1 / 2) w = 0 → ‖w - ⟨A.y₀.1, A.y₀.2⟩‖ ≤ R → ‖w - c‖ ≤ r) : A.StartOK lo hi c ρ := by
  exact local_start_correct hbox hρ hρr hslope hslope' hres hR hfar

end CurveIntegral

end CatalanCore.Uniform.Decay.Machine


#print axioms CatalanCore.Uniform.Decay.Machine.hasDerivAt_polyVal
#print axioms CatalanCore.Uniform.Decay.Machine.norm_polyVal_le
#print axioms CatalanCore.Uniform.Decay.Machine.norm_polyVal_sub_le
#print axioms CatalanCore.Uniform.Decay.Machine.CurveIntegral.pieceOK
#print axioms CatalanCore.Uniform.Decay.Machine.CurveIntegral.startOK
