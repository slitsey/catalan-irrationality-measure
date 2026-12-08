module

public import CatalanCore.Uniform.Decay.Machine.Energy
public import CatalanCore.Uniform.Decay.Machine.EP

@[expose] public section

/-!# DF08 (trial): the generated trial form

Split out of `Trial.lean` so that the type package (`Package.lean`) can mention it before the consumers
(`KrawczykCurve`, `Trial`) take the package. Statement unchanged.
-/
namespace CatalanCore.Uniform.Decay.Machine

/-- The generated description of the trial: which period classes trace the bands of each species (the
density of the curve along their realisations is the species measure), where the levels `ℓ_k` and the
equilibrium energy `D_ρ` are read (rows of `energy`, evaluated as VALUES), and which normalization row
states the mass of each species. No numbers: every quantity is the evaluator's value of a row. -/
structure TrialForm (ep : EP) (n : ℕ) where
  /-- The energy form of the curve: `energy` is `D_ρ`; `rows` hold the levels. -/
  energy : EnergyForm n
  /-- Period classes whose realisations carry the density of species `k` (empty if `countOrd = 0`). -/
  bands : Fin ep.nSp → List PeriodClass
  /-- Period classes of species `k` that carry a free arc (PERIOD-SPEC §9.8): the arc leaves the class's END
  place, a fold, and runs to its first place (`TrialForm.arcCurve`, `IsArc`). -/
  arcs : Fin ep.nSp → List PeriodClass
  /-- The rank of the arc of an arc class among the three level curves leaving its fold, in the order of the
  departure angle `arg (z − b)` (OQ-11; per class, so two arcs from one fold carry their own ranks). -/
  arcIndex : PeriodClass → ℕ := fun _ => 0
  /-- The bank `β` of a band class (MAIN-THEOREM revision 7, "Banks": every arc and every piece of a band of species
  `k` lies in one bank of the species; `0` = the main bank, `δ_0 = 0`). `TrialForm.check` requires every band class of
  species `k` to name an index of the species' bank list. One bank (the default) is the old case. -/
  bank : PeriodClass → ℕ := fun _ => 0
  /-- `ℓ_k` is the value of `energy.rows[levelIdx k]`. -/
  levelIdx : Fin ep.nSp → ℕ
  /-- The normalization row of the form stating `mass(σ_k) = T_k`. -/
  massIdx : Fin ep.nSp → Fin n
  /-- The generated closed form of `∫ V_k dσ_k` (anchor, energy row, route E1): the value of
  `energy.rows[vIdx k]`, built from the curve's moments, the finite parts of the phase at the poles of
  `V_k` and the kink terms. -/
  vIdx : Fin ep.nSp → ℕ
  /-- The generated closed form of `∫ u_k dσ_k` (route E2): the value of `energy.rows[uIdx k]`, the sum over
  the support legs `e` of `cap_e · Re ∫_e F dz`. -/
  uIdx : Fin ep.nSp → ℕ
  /-- The generated deficit `d_k` (route E3): the value of `energy.rows[dIdx k]`. -/
  dIdx : Fin ep.nSp → ℕ
  /-- (R4) Period classes whose realisations carry the contour legs of species `k` (the support of `EP.contMeasure`, where
  the sign `u^β ≥ 0` is read: these are not the band classes, on which `u < 0` on capped pieces). The tie between the EP's
  contour polylines and these legs is the milestone `TrialForm.ContourTie` (stated, not checked). Empty by default. -/
  contour : Fin ep.nSp → List PeriodClass := fun _ => []

end CatalanCore.Uniform.Decay.Machine
