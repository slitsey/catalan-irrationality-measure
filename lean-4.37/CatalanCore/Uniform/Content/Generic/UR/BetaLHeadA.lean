module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadSplit
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupTable
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupLeaf

/-! # Beta lookup head, BH6: part A instantiates the interface

`betaAIface` is `BetaAIface` filled with part A's built definitions and theorems
(`betaFloors`, `betaBasisFrom`, `betaDimGuard_const`, `betaBasis_ok`, `betaGainB0_env_wts`,
`betaWeightAt`, `betaWeightAt_eq`).  Nothing is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

/-- Part A, built. -/
def betaAIface : BetaAIface where
  floors := CatalanCore.Uniform.Content.Generic.UR.betaFloors
  basisFrom := CatalanCore.Uniform.Content.Generic.UR.betaBasisFrom
  dotF := CatalanCore.Uniform.Content.Generic.UR.dotF
  weightAt := CatalanCore.Uniform.Content.Generic.UR.betaWeightAt
  envelope := CatalanCore.Uniform.Content.Generic.UR.betaEnvelope
  dimInt := CatalanCore.Uniform.Content.Generic.UR.betaDimInt
  dimFlag := CatalanCore.Uniform.Content.Generic.UR.betaDimFlag
  dimGuard_const := fun S env lo hi hlt fl hfl d =>
    CatalanCore.Uniform.Content.Generic.UR.betaDimGuard_const S env hlt fl hfl d
  leaf_eq := fun S D env lo hi hlt fl b hfl hb i j k hi' hj hk => by
    have hbok := CatalanCore.Uniform.Content.Generic.UR.betaBasis_ok S D env lo hi fl b hfl hb
    rw [CatalanCore.Uniform.Content.Generic.UR.betaGainB0_env_wts S D env hlt b hbok _ _ _ _ rfl,
      ← CatalanCore.Uniform.Content.Generic.UR.betaWeightRef,
      ← CatalanCore.Uniform.Content.Generic.UR.betaWeightAt_eq i j k hi' hj hk]

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
