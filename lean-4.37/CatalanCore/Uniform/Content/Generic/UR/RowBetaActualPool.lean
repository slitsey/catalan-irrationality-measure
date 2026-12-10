module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolGeometry
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDigitPair
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPooledCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Polynomial Finset OAI.InternalCatalan CatalanMeasure.Parametric

noncomputable section

abbrev BetaPoolVector (P : Parameters) (p : ℕ) := BetaPoolCoordinate P p → ZMod p

abbrev BetaPoolCovector (P : Parameters) (p : ℕ) := BetaPoolVector P p →ₗ[ZMod p] ZMod p

def betaPoolGamma (P : Parameters) (p u : ℕ) : BetaPoolCovector P p :=
  if hu : u ∈ betaPoolG P p then LinearMap.proj (.inl ⟨u,hu⟩) else 0

def betaPoolPhiFree (P : Parameters) (p u : ℕ) : BetaPoolCovector P p :=
  if hu : u ∈ betaPoolF P p then LinearMap.proj (.inr (.inl ⟨u,hu⟩)) else 0

def betaPoolPi (P : Parameters) (p : ℕ) : BetaPoolCovector P p :=
  LinearMap.proj (.inr (.inr ()))

def betaPoolRoot (p : ℕ) : (ZMod p)[X] := (1-X^2)^((p-1)/2+1)

def betaPoolPhiContact (P : Parameters) (p u : ℕ) : BetaPoolCovector P p :=
  ∑ t ∈ range (u+1), (betaPoolRoot p).coeff t • betaPoolGamma P p (u-t)

def betaPoolPhi (P : Parameters) (p u : ℕ) : BetaPoolCovector P p :=
  if u < P.L 1/p then betaPoolPhiContact P p u else betaPoolPhiFree P p u

def betaPoolMoment (P : Parameters) (p J : ℕ) [Fact p.Prime] : BetaPoolCovector P p :=
  (∑ u ∈ range (P.H 1+1), palindromicRatResidue p (momentRatSigned ((u : ℤ)-1) J) • betaPoolPhi P p u) -
    (3/2 : ZMod p) • ∑ u ∈ range (P.H 1), palindromicRatResidue p (zetaRat u J) • betaPoolGamma P p u

def betaPoolColumn (P : Parameters) (p J : ℕ) [Fact p.Prime] : BetaPoolCovector P p :=
  (∑ t ∈ range (P.q 1/p+1), ((-1 : ZMod p)^t*((P.q 1/p).choose t : ZMod p)) •
    betaPoolMoment P p (J+t)) - betaPoolPi P p

def betaPoolPlusF (P : Parameters) (p t : ℕ) : BetaPoolCovector P p :=
  ∑ u ∈ range (P.H 1+1), (u.choose t : ZMod p) • betaPoolPhi P p u

def betaPoolPlusG (P : Parameters) (p t : ℕ) : BetaPoolCovector P p :=
  ∑ u ∈ range (P.H 1+1), (u.choose t : ZMod p) • betaPoolGamma P p u

def betaPoolMinusF (P : Parameters) (p : ℕ) : BetaPoolCovector P p :=
  ∑ u ∈ range (P.H 1+1), ((-1 : ZMod p)^u) • betaPoolPhi P p u

abbrev BetaCommonConstraint (P : Parameters) (p : ℕ) :=
  ↥(betaPoolJ P p) ⊕ Fin ((P.h 1+(p-1)/2)/p) ⊕ Fin (P.h 1/p)

abbrev BetaLocalConstraint (P : Parameters) (p : ℕ) := BetaCommonConstraint P p ⊕ BetaModelRow

def betaPoolCommon (P : Parameters) (p : ℕ) [Fact p.Prime] :
    BetaCommonConstraint P p → BetaPoolCovector P p
  | .inl j => betaPoolColumn P p j.val
  | .inr (.inl t) => betaPoolPlusF P p t
  | .inr (.inr t) => betaPoolPlusG P p t

def betaPoolModelRow (P : Parameters) (p : ℕ) [Fact p.Prime] :
    BetaModelRow → BetaPoolCovector P p
  | .a => betaPoolGamma P p ((P.A 1+1)/p)
  | .l₁ => betaPoolPhiFree P p (P.L 1/p) - betaPoolPhiContact P p (P.L 1/p)
  | .l₂ => betaPoolColumn P p (P.L 1/p-P.q 1/p)
  | .b => betaPoolColumn P p (P.b 1/p)
  | .h₁ => betaPoolGamma P p (P.H 1/p)
  | .h₂ => betaPoolPhiFree P p (P.H 1/p+1)

def betaActualPoolCovector (P : Parameters) (p : ℕ) (j : Fin 4) : BetaPoolCovector P p :=
  ![betaPoolPi P p,betaPoolPlusF P p ((P.h 1+(p-1)/2)/p),
    betaPoolPlusG P p (P.h 1/p),betaPoolMinusF P p] j

/-- One coefficient matrix for the entire finite digit–jet problem.
The six varying rows, common rows and four covectors are shared
among residues where they are used. -/
def betaActualPool (P : Parameters) (p : ℕ) [Fact p.Prime] :
    Matrix (BetaLocalConstraint P p ⊕ Fin 4) (BetaPoolCoordinate P p) (ZMod p) :=
  Matrix.of fun i j =>
    (match i with
      | .inl (.inl u) => betaPoolCommon P p u
      | .inl (.inr u) => betaPoolModelRow P p u
      | .inr u => betaActualPoolCovector P p u) (Pi.single j 1)

def betaActualPoolActive (P : Parameters) (p : ℕ) (s : Fin p) :
    Finset (BetaLocalConstraint P p) :=
  (Finset.univ : Finset (BetaCommonConstraint P p)).image Sum.inl ∪
    (betaFiniteActiveAt P p s).image Sum.inr

def betaActualJetOrder (P : Parameters) (p : ℕ) (j : Fin 4) : ℕ :=
  p-betaFiniteBounds P p j

def betaActualJetWeight (P : Parameters) (p : ℕ)
    (a : Σ j, Fin (betaActualJetOrder P p j)) (s : Fin p) : ZMod p :=
  (if a.1 = 3 then (-1 : ZMod p)^s.val else 1)*(s.val : ZMod p)^a.2.val

def betaActualJetMatrix (P : Parameters) (p : ℕ) [Fact p.Prime] :=
  betaPooledJetMatrix (betaActualPool P p) (betaActualPoolActive P p)
    (betaActualJetOrder P p) (betaActualJetWeight P p)

end

end CatalanCore.Uniform.Content.Generic.UR
