module

public import CatalanCore.Uniform.Content.Generic.UR.RowIRDesign
public import CatalanCore.Uniform.Content.Generic.UR.RowL4Gauss

@[expose] public section

/-! The C27 residue-sum coefficients assembled into the scalar compiled matrix. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

noncomputable section

/-- Formal zeta values at distinct orders are separate Gauss indeterminates. -/
def irZetaAtom (p : ℕ) [Fact p.Prime] (s : ℕ) : GaussK p ℕ :=
  algebraMap (MvPolynomial ℕ ℚ_[p]) (GaussK p ℕ) (MvPolynomial.X s)

theorem ir_zeta_atom_nonneg (p : ℕ) [Fact p.Prime] (s : ℕ) :
    0 ≤ gaussVal p ℕ (irZetaAtom p s) := by
  classical
  calc
    0 ≤ gv (MvPolynomial.X s : MvPolynomial ℕ ℚ_[p]) := by
      rw [le_gv_iff]
      intro m
      rw [MvPolynomial.coeff_X]
      split <;> simp
    _ = gaussVal p ℕ (irZetaAtom p s) :=
      (Valuation.extendToLocalization_apply_map_apply (gaussValA p ℕ)
        (gaussValA_supp p ℕ) (GaussK p ℕ) (MvPolynomial.X s)).symm

/-- All orders which can occur after differentiation in IR1. -/
def irTermOrders (G : GammaData) (n : ℕ) (par : String → ℚ) : Finset ℕ :=
  let C := Conf.ofFamily (G.split n par).family n
  range (C.pts.sup C.poleOrd + G.order + 1)

/-- The normalized residue-sum scalar in the formal zeta basis. -/
def irTermScalar {K : Type*} [Field K] (G : GammaData) (n : ℕ) (par : String → ℚ)
    (ζ : ℕ → K) : K :=
  rowIrCoeff G n par none +
    ∑ s ∈ irTermOrders G n par, rowIrCoeff G n par (some s) * ζ s

/-- Assembly of any coefficientwise IR1 bound on the same scalar. -/
theorem ir_scalar_of_coefficient_bound {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
    (G : GammaData) (n : ℕ) (par : String → ℚ) (c : WithTop ℤ)
    (hc : ∀ z, c ≤ v (rowIrCoeff G n par z))
    (ζ : ℕ → K) (hζ : ∀ s, 0 ≤ v (ζ s)) :
    c ≤ v (irTermScalar G n par ζ) := by
  unfold irTermScalar
  apply le_trans (le_min (hc none) ?_) (v.map_add _ _)
  apply AddValuation.map_le_sum
  intro s _
  rw [AddValuation.map_mul]
  exact (hc (some s)).trans (le_add_of_nonneg_right (hζ s))

theorem ir_term_scalar_bound {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
    (G : GammaData) (n p : ℕ) (par : String → ℚ) (hp : p.Prime) (hpv : PAdicVal v p)
    (hb : ConfRange (Conf.ofFamily (G.split n par).family n) p)
    (ζ : ℕ → K) (hζ : ∀ s, 0 ≤ v (ζ s)) :
    rowIrRead G n p par ≤ v (irTermScalar G n par ζ) :=
  ir_scalar_of_coefficient_bound G n par _
    (rowIrRead_sound G n p par hp hpv hb) ζ hζ

/-- At H=1 the matrix has the normalized IR scalar as its unique entry. -/
def irTermMatrixAt {K : Type*} [Field K] (P : PointForm) (n : ℕ) (ζ : ℕ → K) :
    Option (Matrix (Fin 1) (Fin 1) K) :=
  let term : Option (GammaDesign × GammaData) := do
    let D ← GammaDesign.ofPointForm? P
    let S ← D.summand
    if S.termRoute then
      let G ← D.gammaDataAt? n S
      return (D, G)
    else none
  match term with
  | none => none
  | some (D, G) => some fun _ _ => irTermScalar G n (D.paramAt n) ζ

theorem ir_term_matrix_at_compile {K : Type*} [Field K] (D : GammaDesign)
    (n : ℕ) (ζ : ℕ → K) {S : GammaSummand} (hS : D.summand = some S) (ht : S.termRoute)
    {G : GammaData} (hG : D.gammaDataAt? n S = some G) :
    irTermMatrixAt D.compile n ζ = some (fun _ _ => irTermScalar G n (D.paramAt n) ζ) := by
  simp [irTermMatrixAt, GammaDesign.ofPointForm?_compile, hS, ht, hG] <;> rfl

end

end CatalanCore.Uniform.Content.Generic.UR
