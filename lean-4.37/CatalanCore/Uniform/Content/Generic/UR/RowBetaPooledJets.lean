module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaUniformPool
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPivotCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix

/-- The pooled system has local equations at each residue and one
global packet for each covector. Each pool row is shared across all
residues where it is active. -/
def betaPooledJetMatrix {R I C J : Type*} [CommRing R] [DecidableEq I]
    (pool : Matrix (C ⊕ Fin 4) J R) (active : I → Finset C) (m : Fin 4 → ℕ)
    (weight : (Σ j, Fin (m j)) → I → R) :
    Matrix ((Σ i, active i) ⊕ (Σ j, Fin (m j))) (I × J) R :=
  Matrix.of fun a u => match a with
    | Sum.inl r => if u.1 = r.1 then pool (Sum.inl r.2.val) u.2 else 0
    | Sum.inr j => weight j u.1 * pool (Sum.inr j.1) u.2

theorem betaPooledJetMatrix_map {R S I C J : Type*} [CommRing R] [CommRing S] [DecidableEq I]
    (φ : R →+* S) (pool : Matrix (C ⊕ Fin 4) J R) (active : I → Finset C) (m : Fin 4 → ℕ)
    (weight : (Σ j, Fin (m j)) → I → R) :
    (betaPooledJetMatrix pool active m weight).map φ =
      betaPooledJetMatrix (pool.map φ) active m (fun a i => φ (weight a i)) := by
  ext a u
  rcases a with r | j
  · by_cases h : u.1 = r.1 <;> simp [betaPooledJetMatrix, h]
  · simp [betaPooledJetMatrix]

/-- The rank comparison of Theorem M for the actual pooled equations.
The specialization varies the pool entries and preserves all residue
indices, active sets, jet orders and node weights. -/
theorem betaPooledJetRank_specializes {k I C J : Type*} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq C] [DecidableEq J]
    (pool : Matrix (C ⊕ Fin 4) J k) (active : I → Finset C) (m : Fin 4 → ℕ)
    (weight : (Σ j, Fin (m j)) → I → k) :
    let R := MvPolynomial ((C ⊕ Fin 4) × J) k
    let ψ := algebraMap R (FractionRing R)
    (betaPooledJetMatrix pool active m weight).rank ≤
      ((betaPooledJetMatrix (Matrix.mvPolynomialX (C ⊕ Fin 4) J k) active m
        (fun a i => MvPolynomial.C (weight a i))).map ψ).rank := by
  classical
  let R := MvPolynomial ((C ⊕ Fin 4) × J) k
  let K := FractionRing R
  let ψ := algebraMap R K
  let φ : R →+* k := MvPolynomial.eval (fun ij => pool ij.1 ij.2)
  let X := Matrix.mvPolynomialX (C ⊕ Fin 4) J k
  let A := betaPooledJetMatrix X active m (fun a i => MvPolynomial.C (weight a i))
  change (betaPooledJetMatrix pool active m weight).rank ≤ (A.map ψ).rank
  have hX : X.map φ = pool := by
    ext i j
    change MvPolynomial.eval (fun ij => pool ij.1 ij.2) (MvPolynomial.X (i,j)) = pool i j
    rw [MvPolynomial.eval_X]
  have hA : A.map φ = betaPooledJetMatrix pool active m weight := by
    change (betaPooledJetMatrix X active m (fun a i => MvPolynomial.C (weight a i))).map φ = _
    rw [betaPooledJetMatrix_map, hX]
    congr 1
    funext a i
    change MvPolynomial.eval (fun ij : (C ⊕ Fin 4) × J => pool ij.1 ij.2)
      (MvPolynomial.C (weight a i)) = _
    rw [MvPolynomial.eval_C]
  rw [← hA]
  exact betaRank_specializes φ ψ (IsFractionRing.injective R K) A

end CatalanCore.Uniform.Content.Generic.UR
