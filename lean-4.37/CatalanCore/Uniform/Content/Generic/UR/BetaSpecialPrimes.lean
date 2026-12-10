module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLaw
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildGaussRate
public import CatalanCore.Uniform.Content.Generic.UR.MasterFormulaContent

/-! # Beta-Cauchy special primes

The special-prime fields of the package `ConstructionType betaLaw`: the only special prime of the
Beta-Cauchy design (beta = 1/2) is `2`; score, rate, limit and lower bound are the already built
prime-2 Gauss bound of `RowBetaWildGaussRate`, stated against `betaLaw.valuation`, `betaLaw.scale`.
Row guard `2g < n` is an explicit hypothesis.  Pure arithmetic; no frozen module is imported.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric GaussField Filter
open scoped Topology

noncomputable section

/-- The special primes of the Beta-Cauchy design. -/
def betaSpecial (_S : BetaScheme) : Finset ℕ := {2}

def betaSpecialList (_S : BetaScheme) : List ℕ := [2]

theorem betaSpecialList_nodup (S : BetaScheme) : (betaSpecialList S).Nodup := by
  simp [betaSpecialList]

theorem betaSpecialList_toFinset (S : BetaScheme) :
    (betaSpecialList S).toFinset = betaSpecial S := by
  simp [betaSpecialList, betaSpecial]

theorem betaSpecial_prime (S : BetaScheme) : ∀ p ∈ betaSpecial S, p.Prime := by
  intro p hp
  simp only [betaSpecial, Finset.mem_singleton] at hp
  subst hp
  exact Nat.prime_two

/-- The proved lower sequence at the special prime (the value at `p = 2` is the only one used). -/
def betaSpecialScore (S : BetaScheme) (n _p : ℕ) : ℝ := (betaGaussWildLower S n : ℝ)

/-- The rate: minus the raw 2-adic cost, per square of the dilation scale. -/
def betaSpecialRate (S : BetaScheme) (_p : ℕ) : ℚ := -betaRawWildCost S

/-- The package conversion: a covered HOL description of kind `beta` is a covered scheme. -/
theorem betaSpecial_covers_of_hol (S : BetaScheme) (hS : (HolDescription.beta S).Covers) :
    S.Covers := (beta_covers_iff S).mp hS

theorem betaSpecialRate_tendsto (S : BetaScheme) (hS : S.Covers) (hg : 2 * S.g < S.n)
    (p : ℕ) (_hp : p ∈ betaSpecial S) :
    Tendsto (fun n : ℕ => betaSpecialScore S n p / (n : ℝ) ^ 2) atTop
      (𝓝 ((betaSpecialRate S p : ℚ) : ℝ)) := by
  have h := betaGaussWildLower_limit S hS hg
  simpa [betaSpecialScore, betaSpecialRate] using h

/-- The valuation of `betaLaw` at `2` on the dilation progression is the Gauss valuation of the
raw pencil determinant. -/
theorem betaLaw_valuation_two (S : BetaScheme) (hS : S.Covers) (hM : betaMatched S) (k : ℕ) :
    betaLaw.valuation S (betaLaw.scale S k) 2 =
      gaussVal 2 Unit (betaRawGaussMatrix 2 S (betaLaw.scale S k)).det := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : S.ScaleOK (betaLaw.scale S k) := betaLaw_scale_ok S k
  show betaLawValuation S (betaLaw.scale S k) 2 = _
  unfold betaLawValuation
  rw [dif_pos Nat.prime_two]
  simp [betaCompiledAt_compile 2 S _ hS hM hn, BetaCompiledPencil.det]

theorem betaSpecial_below (S : BetaScheme) (hS : S.Covers) (hM : betaMatched S)
    (hg : 2 * S.g < S.n) (k : ℕ) (p : ℕ) (_hp : p ∈ betaSpecial S) :
    (betaSpecialScore S (betaLaw.scale S k) p : EReal) ≤
      valE (intValQ (betaLaw.valuation S (betaLaw.scale S k) p)) := by
  have hp2 : p = 2 := by simpa [betaSpecial] using _hp
  subst hp2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hN : betaIntegralDilation S (betaLaw.scale S k) :=
    (betaScaleOK_iff S _).mp (betaLaw_scale_ok S k)
  have h := betaGaussWildLower_sound S _ hS hg hN
  rw [← betaLaw_valuation_two S hS hM k] at h
  have h2 := valE_int_monotone h
  simpa [betaSpecialScore] using h2

/-- G239, matched: `(n, b, q, g, h) = (58, 35/4, 3, 21/4, 15/4)`. -/
def betaSpecialG239 : BetaScheme := ⟨1/2, 58, 35/4, 3, 21/4, 15/4, 2, -3/2, .raw⟩

theorem betaSpecialRate_G239 (p : ℕ) : betaSpecialRate betaSpecialG239 p = -366 := by
  norm_num [betaSpecialRate, betaRawWildCost, betaSpecialG239, BetaScheme.Hdeg, BetaScheme.C,
    BetaScheme.L]

theorem betaSpecialG239_covers : betaSpecialG239.Covers := by
  unfold BetaScheme.Covers; norm_num [betaSpecialG239]

theorem betaSpecialG239_matched : betaMatched betaSpecialG239 := by
  unfold betaMatched; norm_num [betaSpecialG239]

theorem betaSpecialG239_guard : 2 * betaSpecialG239.g < betaSpecialG239.n := by
  norm_num [betaSpecialG239]

#print axioms betaSpecialRate_tendsto
#print axioms betaSpecial_below
#print axioms betaSpecialRate_G239
#print axioms betaSpecialG239_covers

end

end CatalanCore.Uniform.Content.Generic.UR
