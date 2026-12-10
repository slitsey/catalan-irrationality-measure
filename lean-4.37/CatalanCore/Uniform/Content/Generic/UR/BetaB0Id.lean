module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdF
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdRowMain

/-! # Beta B0 Id: the seven identity Props of `BetaB0Closed`

`betaB0IdFull`, `betaB0IdPure` (module `BetaB0IdRowMain`), `betaB0IdFA`, `betaB0IdFB`,
`betaB0IdFC`, `betaB0IdDP`, `betaB0IdDL` (module `BetaB0IdF`): the value of each retained
representative atom equals the paper's closed form at every feasible point. -/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- All seven identities. -/
theorem betaB0Id_all :
    BetaB0IdFull ∧ BetaB0IdPure ∧ BetaB0IdFA ∧ BetaB0IdFB ∧ BetaB0IdFC ∧ BetaB0IdDP ∧
      BetaB0IdDL :=
  ⟨betaB0IdFull, betaB0IdPure, betaB0IdFA, betaB0IdFB, betaB0IdFC, betaB0IdDP, betaB0IdDL⟩

end CatalanCore.Uniform.Content.Generic.UR
