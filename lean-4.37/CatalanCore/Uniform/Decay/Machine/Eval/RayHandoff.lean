module

public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurentInf

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# The hand-off from the original tube to the inverted chart of an end at infinity

The ray is tracked on the ORIGINAL curve by ordinary pieces to `T₁` (the end of its last piece `[Ta, T₁]`, disc
`Y`, `0 < Ta < T₁`). The inverted chord starts at `w₀ = 1/Ta` (`u = 0`) and the hand-off sits at `u₁ = 1 - Ta/T₁`
(`w = 1/T₁`, `T = T₁`). The inverted tail piece is `⟨0, u₁, V⟩`, `V = Y · ball(w)^κ` over the ball of
`w ∈ [1/T₁, 1/Ta]` (`rayHand`): it contains `y(T) w^κ` for every `T ∈ [Ta, T₁]` whose `y(T) ∈ Y`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

theorem LegSpec.at_point_ray {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) (hr : l.shape = LegShape.ray) (t : ℝ) :
    (l.at x).point t = cpt x l.start + cpt x l.finish * (t : ℂ) := by
  unfold Leg.point LegSpec.at
  simp only [hr]
  ring

theorem LegSpec.at_velocity_ray {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) (hr : l.shape = LegShape.ray) :
    (l.at x).velocity = cpt x l.finish := by
  simp [Leg.velocity, LegSpec.at, hr]

/-- a ball of `w^κ` from a ball of `w` (`w ≠ 0` is certified by `inv?` when `κ < 0`) -/
def ballZPow? (S : ℕ) (κ : ℤ) (wb : FBall) : Option FBall :=
  if 0 ≤ κ then some (FBall.pow S wb κ.toNat)
  else (FBall.inv? S wb).map fun iw => FBall.pow S iw (-κ).toNat

theorem ballZPow?_sound {S : ℕ} (hS : 0 < S) {κ : ℤ} {wb V : FBall} {w : ℂ} (hw : wb.Contains S w)
    (h : ballZPow? S κ wb = some V) : V.Contains S (w ^ κ) := by
  unfold ballZPow? at h
  by_cases hκ : 0 ≤ κ
  · rw [if_pos hκ] at h
    obtain rfl := Option.some.inj h
    have := FBall.pow_sound hS hw κ.toNat
    rwa [← zpow_natCast, Int.toNat_of_nonneg hκ] at this
  · rw [if_neg hκ] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨iw, hiw, rfl⟩ := h
    obtain ⟨hq0, hiwc⟩ := FBall.inv?_sound hS hw hiw
    have := FBall.pow_sound hS hiwc (-κ).toNat
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow', neg_neg] at this
    exact this

/-- The inverted tail piece of the hand-off at the end `T₁` of the last original piece `tail`
(`0 < Ta < T₁`): `⟨0, 1 - Ta/T₁, Y · ball(w)^κ⟩`. -/
def rayHand {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (κ : ℤ) (tail : TubePiece) : Option TubePiece :=
  if 0 < tail.t₀ ∧ tail.t₀ < tail.t₁ then
    (ballZPow? S κ ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S xs 0
        (1 - tail.t₀ / tail.t₁))).map fun pb =>
      ⟨0, 1 - tail.t₀ / tail.t₁, FBall.mul S tail.disc pb⟩
  else none

theorem invT_handoff {t0 t1 : ℚ} (h0 : 0 < t0) (h1 : 0 < t1) :
    invT (1 / t0) ((1 - t0 / t1 : ℚ) : ℝ) = (t1 : ℝ) := by
  have h0' : (0 : ℝ) < t0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) < t1 := by exact_mod_cast h1
  unfold invT invW
  push_cast
  have : (1 / (t0 : ℝ)) * (1 - (1 - (t0 : ℝ) / t1)) = (t1 : ℝ)⁻¹ := by field_simp; ring
  rw [this, inv_inv]

theorem invT_zero' {t0 : ℚ} (h0 : 0 < t0) : invT (1 / t0) 0 = (t0 : ℝ) := by
  have h0' : (0 : ℝ) < t0 := by exact_mod_cast h0
  unfold invT invW
  push_cast
  field_simp
  simp

theorem rayHand_spec {n S : ℕ} {xs : Fin n → FBall} {κ : ℤ} {tail tailI : TubePiece}
    (h : rayHand S xs κ tail = some tailI) :
    0 < tail.t₀ ∧ tail.t₀ < tail.t₁ ∧ tailI.t₀ = 0 ∧ tailI.t₁ = 1 - tail.t₀ / tail.t₁ := by
  unfold rayHand at h
  by_cases hc : 0 < tail.t₀ ∧ tail.t₀ < tail.t₁
  · rw [if_pos hc] at h
    obtain ⟨pb, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨hc.1, hc.2, rfl, rfl⟩
  · rw [if_neg hc] at h
    exact absurd h (by simp)

/-- The inverted tail piece contains `y w^κ` for every `y` in the original disc and `w = invW u`, `u ∈ [0, u₁]`. -/
theorem rayHand_contains {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {κ : ℤ} {tail tailI : TubePiece}
    (h : rayHand S xs κ tail = some tailI) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (tailI.t₁ : ℝ)) {yv : ℂ}
    (hy : tail.disc.Contains S yv) :
    tailI.disc.Contains S (yv * ((invW (1 / tail.t₀) u : ℝ) : ℂ) ^ κ) := by
  obtain ⟨h0, h01, hI0, hI1⟩ := rayHand_spec h
  unfold rayHand at h
  rw [if_pos ⟨h0, h01⟩] at h
  obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only at hu1 ⊢
  have hball := LegSpec.pieceBall_sound hS (LegSpec.rayChord (n := n) (1 / tail.t₀)) hxs 0
    (1 - tail.t₀ / tail.t₁) (t := u) ⟨by simpa using hu0, hu1⟩
  rw [rayChord_point] at hball
  exact FBall.mul_sound hS hy (ballZPow?_sound hS hball hpb)

/-- The inverted tail piece contains `y(T) w(T)^κ` along the hand-off. -/
theorem rayHand_sound {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {κ : ℤ} {tail tailI : TubePiece}
    (h : rayHand S xs κ tail = some tailI) {yg : ℝ → ℂ}
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (yg t)) :
    ∀ u ∈ Set.Ioo (0 : ℝ) (tailI.t₁ : ℝ),
      tailI.disc.Contains S (yg (invT (1 / tail.t₀) u) * ((invW (1 / tail.t₀) u : ℝ) : ℂ) ^ κ) := by
  obtain ⟨h0, h01, hI0, hI1⟩ := rayHand_spec h
  intro u hu
  have ht1 : 0 < tail.t₁ := h0.trans h01
  have hu1 : (((1 - tail.t₀ / tail.t₁ : ℚ)) : ℝ) < 1 := by
    have : 0 < tail.t₀ / tail.t₁ := div_pos h0 ht1
    push_cast
    have : (0 : ℝ) < ((tail.t₀ / tail.t₁ : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hu2 : u < (((1 - tail.t₀ / tail.t₁ : ℚ)) : ℝ) := by rw [← hI1]; exact hu.2
  have hlt1 : invT (1 / tail.t₀) 0 < invT (1 / tail.t₀) u :=
    invT_lt (by simpa using h0) hu.1 (lt_trans hu2 hu1)
  have hlt2 : invT (1 / tail.t₀) u < invT (1 / tail.t₀) ((1 - tail.t₀ / tail.t₁ : ℚ) : ℝ) :=
    invT_lt (by simpa using h0) hu2 hu1
  rw [invT_zero' h0] at hlt1
  rw [invT_handoff h0 ht1] at hlt2
  exact rayHand_contains hS hxs h hu.1.le hu.2.le (hdisc _ ⟨hlt1, hlt2⟩)

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.rayHand_sound
#print axioms CatalanCore.Uniform.Decay.Machine.rayHand_contains
