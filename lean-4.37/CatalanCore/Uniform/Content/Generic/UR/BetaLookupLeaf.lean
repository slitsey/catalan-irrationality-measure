module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupAtom
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Template

/-! # Beta shared lookup: the gain leaf from the window basis

`betaGainB0_env`: on a window with basis `b` the compile of the B0 gain leaf is the envelope of
the dot-product forms of its atoms.  No atom `GExpr` is built: the weights come from the atom
indices (`betaB0Atoms`) or, through `betaGainB0_env_wts`, from the type weight table
(BetaLookupTable).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric
open CatalanCore.Uniform.Content.Generic.UR.IntEval

noncomputable section

/-- The kernel-form atoms of the type `(d, π, σ)`. -/
def betaB0Atoms (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) : List BetaEulerAtom :=
  let D := betaB0Sig d π σ
  (betaB0Idx D).map (betaB0Atom D)

/-- The envelope of one-run forms on a window: exactly the run list `compileAtI` produces for
`foldr .max 0` over one-run atoms. -/
def betaEnvelope (lo hi : Pt) (forms : List F) : List (R F) :=
  forms.foldr (fun f acc => extremaI false (single lo hi f) acc)
    (single lo hi ((0 : ℤ), (0 : ℤ)))

theorem betaGainFold_env (S : BetaScheme) (D : ℕ) (env : List ℤ) {lo hi : Pt}
    (hlt : lo.lt hi = true) (b : List F) (hb : BetaBasisOK S D env lo hi b) (π : List (Fin 4))
    (Dg : BetaB0Sig) :
    ∀ L : List BetaB0Idx,
      compileAtI D env lo hi
          (L.foldr (fun a acc => GExpr.max (betaAtomExpr S π (betaB0Atom Dg a)) acc) betaZeroE) =
        some (betaEnvelope lo hi ((L.map (betaB0Atom Dg)).map fun A => dotF (atomWeights π A) b))
  | [] => by
    simp [betaEnvelope, betaZeroE_compile]
  | a :: L => by
    have ih := betaGainFold_env S D env hlt b hb π Dg L
    simp only [List.foldr_cons, List.map_cons, betaEnvelope] at ih ⊢
    rw [compileAtI, betaAtom_dot S D env hlt b hb π _, ih]
    simp [single_of_lt hlt]

theorem betaGainB0_env (S : BetaScheme) (D : ℕ) (env : List ℤ) {lo hi : Pt}
    (hlt : lo.lt hi = true) (b : List F) (hb : BetaBasisOK S D env lo hi b) (d : ℕ)
    (π : List (Fin 4)) (σ : List (Fin 3)) :
    compileAtI D env lo hi (betaGainExprB0 S d π σ) =
      some (betaEnvelope lo hi ((betaB0Atoms d π σ).map fun A => dotF (atomWeights π A) b)) := by
  unfold betaGainExprB0 betaB0Atoms
  exact betaGainFold_env S D env hlt b hb π _ _

theorem betaGainB0_env_wts (S : BetaScheme) (D : ℕ) (env : List ℤ) {lo hi : Pt}
    (hlt : lo.lt hi = true) (b : List F) (hb : BetaBasisOK S D env lo hi b) (d : ℕ)
    (π : List (Fin 4)) (σ : List (Fin 3)) (wts : List (List ℤ))
    (hw : wts = (betaB0Atoms d π σ).map (atomWeights π)) :
    compileAtI D env lo hi (betaGainExprB0 S d π σ) =
      some (betaEnvelope lo hi (wts.map fun w => dotF w b)) := by
  rw [betaGainB0_env S D env hlt b hb d π σ, hw, List.map_map]
  rfl

end

end CatalanCore.Uniform.Content.Generic.UR
