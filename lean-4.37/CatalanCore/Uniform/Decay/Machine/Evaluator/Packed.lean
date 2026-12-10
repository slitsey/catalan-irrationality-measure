module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.BoundsSound

@[expose] public section

set_option linter.style.longLine false

/-! # The fast evaluator: bounds on one piece, in packed integer arithmetic -/
namespace CatalanCore.Uniform.Decay.Machine.Fast

/-- The Gaussian polynomial with coefficients `l / 2^B`, at `τ`. -/
noncomputable def polyAt (B : ℕ) (l : List (ℤ × ℤ)) (τ : ℝ) : ℂ :=
  l.foldr (fun a s => ((a.1 : ℂ) + a.2 * Complex.I) / 2 ^ B + τ * s) 0

/-- One piece: centre `t₀`, half-width `h`, the polynomials `Y`, `G` and the number `q`, over `2^B`. -/
structure Piece where
  t₀ : ℚ
  h : ℚ
  B : ℕ
  Y : List (ℤ × ℤ)
  G : List (ℤ × ℤ)
  q : ℤ × ℤ

/-- The bounds that `CurveIntegral.pieceOK` asks for. -/
structure Bounds where
  W : ℚ
  WG : ℚ
  εR : ℚ
  εE : ℚ
  κ : ℚ

/-- What is computed once per integral, before the pieces (the owner fills this in). -/
structure Prepared (n : ℕ) where
  A : CurveIntegral n
  xd : Fin n → ℚ
  packed : Packing.PreparedIntegral n

def prepare {n : ℕ} (A : CurveIntegral n) (xd : Fin n → ℚ) : Prepared n := ⟨A, xd, Packing.prepareIntegral A xd⟩

/-- The bounds on a piece, computed. -/
def Piece.bounds {n : ℕ} (p : Piece) (d : Prepared n) : Option Bounds :=
  (Packing.boundsProgram d.packed p.t₀ p.h p.B p.Y p.G p.q).map
    fun b => ⟨b.W,b.WG,b.residual,b.error,b.denominator⟩

theorem Piece.bounds_sound {n : ℕ} {A : CurveIntegral n} {xd : Fin n → ℚ} {p : Piece} {β : Bounds}
    (hβ : p.bounds (prepare A xd) = some β) (hh : 0 < p.h) (h0 : 0 ≤ p.t₀ - p.h) (h1 : p.t₀ + p.h ≤ 1) (t : ℝ) (ht : |t - p.t₀| ≤ p.h) :
    let x : Fin n → ℝ := fun k => xd k
    let Φ := polyAt p.B p.Y ((t - p.t₀) / p.h)
    let G := polyAt p.B p.G ((t - p.t₀) / p.h)
    let q : ℂ := ((p.q.1 : ℂ) + p.q.2 * Complex.I) / 2 ^ p.B
    ‖Φ‖ ≤ β.W ∧ ‖G‖ ≤ β.WG ∧ ‖1 - q * polyVal (derivY A.P) x t Φ‖ ≤ 1 / 16 ∧ ‖polyVal A.P x t Φ‖ ≤ β.εR ∧
      ‖polyVal A.num x t Φ - G * polyVal A.den x t Φ‖ ≤ β.εE ∧ β.κ ≤ ‖polyVal A.den x t Φ‖ := by
  change (Packing.boundsProgram (Packing.prepareIntegral A xd) p.t₀ p.h p.B p.Y p.G p.q).map
    (fun b => Bounds.mk b.W b.WG b.residual b.error b.denominator) = some β at hβ
  cases hb : Packing.boundsProgram (Packing.prepareIntegral A xd) p.t₀ p.h p.B p.Y p.G p.q with
  | none => simp only [hb, Option.map_none, reduceCtorEq] at hβ
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at hβ
    cases hβ
    let τ : ℝ := (t-(p.t₀ : ℝ))/(p.h : ℝ)
    have hτ : |τ| ≤ 1 := by
      dsimp [τ]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < p.h from Rat.cast_pos.mpr hh)]
      exact (div_le_one (Rat.cast_pos.mpr hh)).mpr ht
    have htime : (p.t₀ : ℝ)+(p.h : ℝ)*τ = t := by
      dsimp [τ]
      field_simp [ne_of_gt hh]
      <;> ring
    have hinput (cs : List (ℤ × ℤ)) :
        (Packing.inputCircuit p.B cs).value (τ : ℂ) = polyAt p.B cs τ := by
      simpa only [Packing.inputCircuit, Packing.ScaledCircuit.value, polyAt,
        Nat.cast_pow, Nat.cast_ofNat] using
          Packing.coefficientCircuit_scaled_value cs (τ : ℂ) ((2 : ℂ)^p.B)
    have hs := Packing.boundsProgram_sound A xd p.t₀ p.h p.B p.Y p.G p.q b hb τ hτ
    simpa only [hinput, htime] using hs

#print axioms Piece.bounds_sound

end CatalanCore.Uniform.Decay.Machine.Fast
