module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Chain
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Ends
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Enclosure

@[expose] public section

set_option linter.style.longLine false

/-! # The evaluator: pieces end to end give the integral -/
namespace CatalanCore.Uniform.Decay.Machine.CurveIntegral

open MeasureTheory Set

variable {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {x : Fin n → ℝ} {y : ℝ → ℂ}

theorem Chain.sound {a d c ρ I E} (h : A.Chain lo hi a c ρ d I E) (ha : a ∈ Ioo (0 : ℝ) 1) (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (hs : ‖y a - c‖ ≤ ρ) : ‖(∫ t in a..d, A.integrand x y t) - I‖ ≤ E := by
  exact chain_sound_proof h ha hx hy hs

/-- The two ends, cut at `η`. -/
theorem norm_ends_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hy : A.IsBranch x y) (hb : A.Bounded x y) :
    ‖(∫ t in Ioo (0 : ℝ) 1, A.integrand x y t) - ∫ t in η..(1 - η), A.integrand x y t‖ ≤ 4 * A.C * η ^ (1 - (A.s : ℝ)) / (1 - A.s) := by
  exact norm_ends_proof hη hη' hy hb

theorem enclosure {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) {c I₀ I₁ : ℂ} {ρ E₀ E₁ : ℝ} (hs : A.StartOK lo hi c ρ)
    (h₁ : A.Chain lo hi (1 / 2) c ρ (1 - η) I₁ E₁) (h₀ : A.Chain lo hi (1 / 2) c ρ η I₀ E₀) (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (hb : A.Bounded x y) :
    |(∫ t in Ioo (0 : ℝ) 1, A.integrand x y t).re - (I₁ - I₀).re| ≤ E₁ + E₀ + 4 * A.C * η ^ (1 - (A.s : ℝ)) / (1 - A.s) := by
  exact enclosure_proof hη hη' hs h₁ h₀ hx hy hb

/-! ## NOTES (2026-12-07)
`Chain.sound` preserves its fixed statement: the initial endpoint is interior, the parameter
is in the box, and a branch starts within its supplied radius. Induction uses `PieceOK.branch_near`
to transport the radius to the next endpoint, and `PieceOK.integral_error` to add the integral
error. Both directions use one `uIcc` argument.

`PieceOK.branch_near hp ha hb hx hy hs b right_mem_uIcc` is the endpoint fact for Program:
if the branch starts within `r` of `Φ a`, it ends within `ρ` of `Φ b`.

`norm_ends_le` needs exactly the stated positive cutoff, cutoff at most one half, branch,
and boundedness hypotheses. Boundedness forces `C ≥ 0`; the exponent assumption implies
`(1-t)^(-s) ≤ (1-t)^(-1) ≤ 2` on the left half. An integrable power majorant bounds each
end by `2 C η^(1-s)/(1-s)`. Reflection handles the other end, and adjacent interval
identities combine them. There is no assumption that `s ≥ 0`.

`enclosure` combines `Chain.sound` for the two chains starting at one half with the end
estimate and `Complex.abs_re_le_norm`. All three final results are independent of peer
placeholder proofs. No statement, hypothesis or data condition was changed.
-/

#print axioms Chain.sound
#print axioms PieceOK.branch_near
#print axioms norm_ends_le
#print axioms enclosure

end CatalanCore.Uniform.Decay.Machine.CurveIntegral



