module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLaw
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoleScale
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombCutArithmetic

/-! # Beta template: the seven forms, residues, the floor binding and the dimension (BT-res, BT-dim)

Design `BETA-TEMPLATE-DESIGN.md` §2.1 and §3.  The seven reciprocal forms `betaForm S k` have the
discrete value `betaNum P p k / p` where `P = betaParametersAt S n`; `betaRes S k` is the physical
residue `betaNum P p k % p` (BT-res) and `betaDimI S` is the dimension integer `χ₀ + 3` (BT-dim),
in `[2, 8]` at every odd `p` (exact integer arithmetic, no hypothesis on the design).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- A rational constant as a coefficient. -/
def betaC (r : ℚ) : Coeff := ⟨r, .constant 1⟩

/-- Intercepts, slopes and offsets of the seven forms (a form has the value
`intercept + slope * (n/p) + offset / p`). -/
def betaIcpt : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 1 / 2]
def betaSlope (S : BetaScheme) : Fin 7 → ℚ := ![S.b, S.A, S.L, S.Hdeg, S.q, S.h, S.h]
def betaOff : Fin 7 → ℚ := ![0, 1, 0, 0, 0, 0, -1 / 2]

/-- The seven reciprocal forms: `b n/p`, `(A n + 1)/p`, `L n/p`, `H n/p`, `q n/p`, `h n/p`,
`(h n + (p-1)/2)/p` (the last for odd `p`). -/
def betaForm (S : BetaScheme) (k : Fin 7) : ReciprocalAffine :=
  ⟨betaC (betaIcpt k), betaC (betaSlope S k), betaC (betaOff k)⟩

/-- The seven natural numbers whose residues mod `p` are the cuts and plus bounds. -/
def betaNum (P : Parameters) (p : ℕ) : Fin 7 → ℕ :=
  ![P.b 1, P.A 1 + 1, P.L 1, P.H 1, P.q 1, P.h 1, P.h 1 + (p - 1) / 2]

/-- The residue `betaNum % p` as a physical expression. -/
def betaRes (S : BetaScheme) (k : Fin 7) : GExpr := .residue (betaForm S k)

/-- The dimension integer `5 + 2⌊F₃⌋ - ⌊F₁⌋ - 2⌊F₂⌋ + ⌊F₀⌋ + ⌊F₄⌋ - ⌊F₅⌋ - ⌊F₆⌋`. -/
def betaDimI (S : BetaScheme) : IExpr :=
  let fl : Fin 7 → IExpr := fun k => .floor (betaForm S k).toAffine
  .add (.coefficient (.constant 5))
    (.add (.mul (.coefficient (.constant 2)) (fl 3))
      (.add (.neg (fl 1))
        (.add (.neg (.mul (.coefficient (.constant 2)) (fl 2)))
          (.add (fl 0) (.add (fl 4) (.add (.neg (fl 5)) (.neg (fl 6))))))))

theorem GExpr.indices_self (k : ℤ) : GExpr.indices k k = [k] := by
  simp [GExpr.indices]

/-- The floor binding: the seven floors `⌊F_k⌋` become the bound indices; `k_t` has env index
`6 - t` (the innermost binder is `k₆`). -/
def betaBind (S : BetaScheme) (E : GExpr) : GExpr :=
  let b : Fin 7 → GExpr → GExpr := fun k body =>
    .sum (.floor (betaForm S k).toAffine) (.floor (betaForm S k).toAffine) body
  b 0 (b 1 (b 2 (b 3 (b 4 (b 5 (b 6 E))))))

/-- The environment of the seven floors, innermost binder first. -/
def betaEnv (P : Parameters) (p : ℕ) : List ℤ :=
  [((betaNum P p 6 / p : ℕ) : ℤ), ((betaNum P p 5 / p : ℕ) : ℤ), ((betaNum P p 4 / p : ℕ) : ℤ),
    ((betaNum P p 3 / p : ℕ) : ℤ), ((betaNum P p 2 / p : ℕ) : ℤ), ((betaNum P p 1 / p : ℕ) : ℤ),
    ((betaNum P p 0 / p : ℕ) : ℤ)]

/-! ### Casts of the integral parameters -/

theorem betaPar_cast (S : BetaScheme) {n : ℕ} (hcov : S.Covers) (hI : S.ScaleOK n) :
    let P := betaParametersAt S n
    (P.b 1 : ℚ) = S.b * n ∧ (P.A 1 : ℚ) = S.A * n ∧ (P.L 1 : ℚ) = S.L * n ∧
      (P.H 1 : ℚ) = S.Hdeg * n ∧ (P.q 1 : ℚ) = S.q * n ∧ (P.h 1 : ℚ) = S.h * n ∧
      (P.n 1 : ℚ) = S.n * n ∧ (P.g 1 : ℚ) = S.g * n :=
  have h := betaParametersAt_orders S n hcov ((betaScaleOK_iff S n).mp hI)
  have h' := betaParametersAt_exact S n hcov ((betaScaleOK_iff S n).mp hI)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
    by simpa [Parameters.n] using h'.1, by simpa [Parameters.g] using h'.2.2.2.1⟩

theorem nat_floor_div_real (N p : ℕ) (hp : 0 < p) : ⌊(N : ℝ) / p⌋ = ((N / p : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := Nat.div_add_mod N p
  have h2 := Nat.mod_lt N hp
  have e : (N : ℝ) = p * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h3 : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ ((N % p : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Int.cast_natCast]
  generalize ((N / p : ℕ) : ℝ) = q at *
  generalize ((N % p : ℕ) : ℝ) = r at *
  constructor
  · rw [le_div_iff₀ hp']; nlinarith
  · rw [div_lt_iff₀ hp']; nlinarith

theorem nat_residue_real (N p : ℕ) (hp : 0 < p) :
    (p : ℝ) * ((N : ℝ) / p - ⌊(N : ℝ) / p⌋) = ((N % p : ℕ) : ℝ) := by
  rw [nat_floor_div_real N p hp]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 := Nat.div_add_mod N p
  have e : (N : ℝ) = p * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) := by exact_mod_cast h1.symm
  simp only [Int.cast_natCast]
  generalize ((N / p : ℕ) : ℝ) = q at *
  generalize ((N % p : ℕ) : ℝ) = r at *
  rw [e]
  field_simp
  ring

/-- The `(p-1)/2` of an odd prime as a real. -/
theorem betaHalf_cast {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have h1 := hp.one_lt
  have e : p = 2 * ((p - 1) / 2) + 1 := by omega
  have e' : (p : ℝ) = 2 * (((p - 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast e
  linarith

/-- The arithmetic core of BT-dim: with `p = 2m+1` and the linear relation among the seven
numbers, the quotient combination lies in `[-3, 3]`. -/
theorem chi_arith (p m a0 a1 a2 a3 a4 a5 : ℕ) (hm : p = 2 * m + 1)
    (hrel : 2 * a3 + a0 + a4 + 1 + m = a1 + 2 * a2 + a5 + (a5 + m)) :
    2 ≤ 2 + 2 * ((a3 / p : ℕ) : ℤ) - ((a1 / p : ℕ) : ℤ) - 2 * ((a2 / p : ℕ) : ℤ) +
        ((a0 / p : ℕ) : ℤ) + ((a4 / p : ℕ) : ℤ) - ((a5 / p : ℕ) : ℤ) -
        (((a5 + m) / p : ℕ) : ℤ) + 3 ∧
      2 + 2 * ((a3 / p : ℕ) : ℤ) - ((a1 / p : ℕ) : ℤ) - 2 * ((a2 / p : ℕ) : ℤ) +
        ((a0 / p : ℕ) : ℤ) + ((a4 / p : ℕ) : ℤ) - ((a5 / p : ℕ) : ℤ) -
        (((a5 + m) / p : ℕ) : ℤ) + 3 ≤ 8 := by
  have hp0 : 0 < p := by omega
  have e0 := Nat.div_add_mod a0 p
  have e1 := Nat.div_add_mod a1 p
  have e2 := Nat.div_add_mod a2 p
  have e3 := Nat.div_add_mod a3 p
  have e4 := Nat.div_add_mod a4 p
  have e5 := Nat.div_add_mod a5 p
  have e6 := Nat.div_add_mod (a5 + m) p
  have l0 := Nat.mod_lt a0 hp0
  have l1 := Nat.mod_lt a1 hp0
  have l2 := Nat.mod_lt a2 hp0
  have l3 := Nat.mod_lt a3 hp0
  have l4 := Nat.mod_lt a4 hp0
  have l5 := Nat.mod_lt a5 hp0
  have l6 := Nat.mod_lt (a5 + m) hp0
  have hr : m ≤ a5 % p + (a5 + m) % p ∧ a5 % p + (a5 + m) % p ≤ 3 * m := by
    have h : (a5 + m) % p = (a5 % p + m) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show m < p by omega)]
    rcases lt_or_ge (a5 % p + m) p with h' | h'
    · rw [h, Nat.mod_eq_of_lt h']; omega
    · rw [h, Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (show a5 % p + m - p < p by omega)]; omega
  generalize a0 / p = q0 at *
  generalize a1 / p = q1 at *
  generalize a2 / p = q2 at *
  generalize a3 / p = q3 at *
  generalize a4 / p = q4 at *
  generalize a5 / p = q5 at *
  generalize (a5 + m) / p = q6 at *
  generalize a0 % p = r0 at *
  generalize a1 % p = r1 at *
  generalize a2 % p = r2 at *
  generalize a3 % p = r3 at *
  generalize a4 % p = r4 at *
  generalize a5 % p = r5 at *
  generalize (a5 + m) % p = r6 at *
  have z0 : (p : ℤ) * q0 + r0 = a0 := by exact_mod_cast e0
  have z1 : (p : ℤ) * q1 + r1 = a1 := by exact_mod_cast e1
  have z2 : (p : ℤ) * q2 + r2 = a2 := by exact_mod_cast e2
  have z3 : (p : ℤ) * q3 + r3 = a3 := by exact_mod_cast e3
  have z4 : (p : ℤ) * q4 + r4 = a4 := by exact_mod_cast e4
  have z5 : (p : ℤ) * q5 + r5 = a5 := by exact_mod_cast e5
  have z6 : (p : ℤ) * q6 + r6 = a5 + m := by exact_mod_cast e6
  have zr : 2 * (a3 : ℤ) + a0 + a4 + 1 + m = a1 + 2 * a2 + a5 + (a5 + m) := by exact_mod_cast hrel
  have zp : (p : ℤ) = 2 * m + 1 := by exact_mod_cast hm
  have key : (p : ℤ) * (2 * q3 - q1 - 2 * q2 + q0 + q4 - q5 - q6) =
      -(1 + (m : ℤ)) - 2 * r3 + r1 + 2 * r2 - r0 - r4 + r5 + r6 := by
    linear_combination 2 * z3 - z1 - 2 * z2 + z0 + z4 - z5 - z6 + zr
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0
  have b0 : (r0 : ℤ) ≤ p - 1 := by have : r0 < p := l0; omega
  have b3 : (r3 : ℤ) ≤ p - 1 := by have : r3 < p := l3; omega
  have b4 : (r4 : ℤ) ≤ p - 1 := by have : r4 < p := l4; omega
  have b1 : (r1 : ℤ) ≤ p - 1 := by have : r1 < p := l1; omega
  have b2 : (r2 : ℤ) ≤ p - 1 := by have : r2 < p := l2; omega
  have hr1 : (m : ℤ) ≤ r5 + r6 := by exact_mod_cast hr.1
  have hr2 : (r5 : ℤ) + r6 ≤ 3 * m := by exact_mod_cast hr.2
  have n0 : (0 : ℤ) ≤ r0 := Int.natCast_nonneg _
  have n1 : (0 : ℤ) ≤ r1 := Int.natCast_nonneg _
  have n2 : (0 : ℤ) ≤ r2 := Int.natCast_nonneg _
  have n3 : (0 : ℤ) ≤ r3 := Int.natCast_nonneg _
  have n4 : (0 : ℤ) ≤ r4 := Int.natCast_nonneg _
  obtain ⟨D, hDd⟩ : ∃ D : ℤ, D = 2 * (q3 : ℤ) - q1 - 2 * q2 + q0 + q4 - q5 - q6 := ⟨_, rfl⟩
  rw [← hDd] at key
  constructor
  · by_contra hc
    have hD : D ≤ -4 := by omega
    have := mul_le_mul_of_nonneg_left hD hpz.le
    linarith
  · by_contra hc
    have hD : 4 ≤ D := by omega
    have := mul_le_mul_of_nonneg_left hD hpz.le
    linarith

theorem betaFiniteChiZero_range (P : Parameters) {p : ℕ} (hp : 0 < p) (hodd : p % 2 = 1) :
    2 ≤ betaFiniteChiZero P p + 3 ∧ betaFiniteChiZero P p + 3 ≤ 8 := by
  have hm' : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hrel : 2 * P.H 1 + P.b 1 + P.q 1 + 1 + (p - 1) / 2 =
      (P.A 1 + 1) + 2 * P.L 1 + P.h 1 + (P.h 1 + (p - 1) / 2) := by
    simp only [Parameters.H, Parameters.C, Parameters.L, Parameters.A, Parameters.n,
      Parameters.b, Parameters.q, Parameters.g, Parameters.h]
    omega
  have := chi_arith p ((p - 1) / 2) (P.b 1) (P.A 1 + 1) (P.L 1) (P.H 1) (P.q 1) (P.h 1) hm' hrel
  unfold betaFiniteChiZero
  exact this

section

variable (S : BetaScheme) {n p : ℕ} (hcov : S.Covers) (hI : S.ScaleOK n) (hp : p.Prime)
  (hp2 : p ≠ 2)

include hcov hI hp hp2

/-- Every form has discrete value `betaNum / p`. -/
theorem betaForm_disc (env : List ℤ) (k : Fin 7) :
    ((betaForm S k).disc env n p : ℝ) =
      ((betaNum (betaParametersAt S n) p k : ℕ) : ℝ) / p := by
  obtain ⟨hb, hA, hL, hH, hq, hh, -, -⟩ := betaPar_cast S hcov hI
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb' := congrArg (Rat.cast : ℚ → ℝ) hb
  have hA' := congrArg (Rat.cast : ℚ → ℝ) hA
  have hL' := congrArg (Rat.cast : ℚ → ℝ) hL
  have hH' := congrArg (Rat.cast : ℚ → ℝ) hH
  have hq' := congrArg (Rat.cast : ℚ → ℝ) hq
  have hh' := congrArg (Rat.cast : ℚ → ℝ) hh
  push_cast at hb' hA' hL' hH' hq' hh'
  have hm := betaHalf_cast hp hp2
  unfold ReciprocalAffine.disc ReciprocalAffine.toAffine
  fin_cases k <;>
    simp [betaForm, betaIcpt, betaSlope, betaOff, betaNum, betaC, Coeff.eval, ICoeff.eval, Affine.disc, Nat.cast_add,
      hb', hA', hL', hH', hq', hh', hm] <;>
    field_simp <;> ring

theorem betaForm_core (k : Fin 7) :
    ((betaIcpt k : ℚ) : ℝ) + (betaSlope S k : ℝ) * ((n : ℝ) / p) + (betaOff k : ℝ) / p =
      ((betaNum (betaParametersAt S n) p k : ℕ) : ℝ) / p := by
  have := betaForm_disc S hcov hI hp hp2 [] k
  simpa [betaForm, betaC, Coeff.eval, ICoeff.eval, ReciprocalAffine.disc,
    ReciprocalAffine.toAffine, Affine.disc] using this

/-- BT-res: the residue expression is the natural residue `betaNum % p`. -/
theorem betaRes_disc (env : List ℤ) (k : Fin 7) :
    (betaRes S k).discAt env n p = ((betaNum (betaParametersAt S n) p k % p : ℕ) : ℝ) := by
  unfold betaRes GExpr.discAt
  rw [betaForm_disc S hcov hI hp hp2 env k, nat_residue_real _ _ hp.pos]

theorem betaForm_floor (env : List ℤ) (k : Fin 7) :
    ⌊((betaForm S k).toAffine.disc env n p : ℝ)⌋ =
      ((betaNum (betaParametersAt S n) p k / p : ℕ) : ℤ) := by
  have h := betaForm_disc S hcov hI hp hp2 env k
  change ⌊((betaForm S k).disc env n p : ℝ)⌋ = _
  rw [h, nat_floor_div_real _ _ hp.pos]

/-- BT-dim: the dimension integer is `χ₀ + 3`. -/
theorem betaDimI_disc (env : List ℤ) :
    (betaDimI S).disc env n p = betaFiniteChiZero (betaParametersAt S n) p + 3 := by
  have hf := betaForm_floor S hcov hI hp hp2 env
  simp only [betaDimI, IExpr.disc, ICoeff.eval, hf]
  simp [betaNum, betaFiniteChiZero]
  ring

theorem betaBind_disc (E : GExpr) :
    (betaBind S E).discAt [] n p = E.discAt (betaEnv (betaParametersAt S n) p) n p := by
  have hf := betaForm_floor S hcov hI hp hp2
  simp only [betaBind, GExpr.discAt, IExpr.disc, hf, GExpr.indices_self, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

theorem betaDimI_range (env : List ℤ) :
    2 ≤ (betaDimI S).disc env n p ∧ (betaDimI S).disc env n p ≤ 8 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rw [betaDimI_disc S hcov hI hp hp2]
  exact betaFiniteChiZero_range _ hp.pos hodd

end

end

end CatalanCore.Uniform.Content.Generic.UR
