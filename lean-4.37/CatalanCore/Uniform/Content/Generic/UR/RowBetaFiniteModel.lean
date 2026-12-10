module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaAtoms
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDescriptor

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric CatalanCore.Uniform.Content.Generic.HOL

def betaFiniteCuts (P : Parameters) (p : ℕ) : Fin 4 → ℕ :=
  ![P.b 1 % p, (P.A 1 + 1) % p, P.L 1 % p, P.H 1 % p]

def betaFiniteCutOrder (P : Parameters) (p : ℕ) : List (Fin 4) :=
  ([0, 1, 2, 3] : List (Fin 4)).mergeSort fun i j =>
    decide (betaFiniteCuts P p i < betaFiniteCuts P p j ∨
      (betaFiniteCuts P p i = betaFiniteCuts P p j ∧ i ≤ j))

def betaFiniteLength (P : Parameters) (p : ℕ) (i : Fin 5) : ℕ :=
  let endpoints := [0] ++ (betaFiniteCutOrder P p).map (betaFiniteCuts P p) ++ [p]
  endpoints[i.val + 1]?.getD p - endpoints[i.val]?.getD 0

def betaFiniteBounds (P : Parameters) (p : ℕ) : Fin 4 → ℕ :=
  let m := (p - 1) / 2
  ![P.q 1 % p, p - (P.h 1 + m) % p, p - P.h 1 % p, p - m]

def betaFiniteChiZero (P : Parameters) (p : ℕ) : ℤ :=
  2 + 2 * ((P.H 1 / p : ℕ) : ℤ) - ((P.A 1 + 1) / p : ℕ) - 2 * (P.L 1 / p : ℕ) +
    (P.b 1 / p : ℕ) + (P.q 1 / p : ℕ) - (P.h 1 / p : ℕ) - ((P.h 1 + (p - 1) / 2) / p : ℕ)

def betaFiniteSignature (P : Parameters) (p : ℕ) : BetaAtomSignature :=
  ⟨(betaFiniteChiZero P p + 3).toNat, betaActiveAfter (betaFiniteCutOrder P p),
    betaPlusOrder fun j => betaFiniteBounds P p j⟩

def BetaEulerAtom.finiteValue (A : BetaEulerAtom) (P : Parameters) (p : ℕ) : ℤ :=
  (p : ℤ) * A.constant + (∑ i, A.lengthWeight i * betaFiniteLength P p i) +
    ∑ j, A.boundWeight j * betaFiniteBounds P p j

/-- The finite integral atom maximum. Its entries include the `A+1`
cut and the exact minus budget `(p+1)/2` before passing to density. -/
def betaFiniteEulerMaximum (P : Parameters) (p : ℕ) : ℕ :=
  ((betaEulerAtoms (betaFiniteSignature P p)).foldl
    (fun best (a : BetaEulerAtom) => max best (a.finiteValue P p)) 0).toNat

theorem BetaEulerAtom.finiteValue_normalized (A : BetaEulerAtom) (P : Parameters) {p : ℕ} (hp : p ≠ 0) :
    (A.finiteValue P p : ℚ) = (p : ℚ) * A.value
      (fun i => betaFiniteLength P p i / (p : ℚ)) (fun j => betaFiniteBounds P p j / (p : ℚ)) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  simp only [BetaEulerAtom.finiteValue, BetaEulerAtom.value, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_sum, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hp']
  · apply Finset.sum_congr rfl
    intro j _
    field_simp [hp']

end CatalanCore.Uniform.Content.Generic.UR
