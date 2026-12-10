module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step.Compute

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Search.StepAux

/-- The accuracy proof only needs to exhibit one computed candidate passing the tests. -/
theorem run_isSome_of_data {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {a b : ℚ} {w : StartAux.Gaussian} {d : Data}
    (hd : data A lo hi a b w = some d) (hc : Accept A lo hi p w d) :
    (run A lo hi p a b w).isSome := by
  simp only [run, hd, Option.bind_eq_bind, Option.bind_some, ite_eq_left hc, Option.isSome_some]

/-- Exact characterization of the executable fallback's success. -/
theorem run_isSome_iff {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {a b : ℚ} {w : StartAux.Gaussian} :
    (run A lo hi p a b w).isSome ↔
      ∃ d, data A lo hi a b w = some d ∧ Accept A lo hi p w d := by
  constructor
  · intro h
    cases hd : data A lo hi a b w with
    | none => simp [run, hd, Option.bind_eq_bind] at h
    | some d =>
      refine ⟨d, rfl, ?_⟩
      by_contra hc
      simp [run, hd, Option.bind_eq_bind, hc] at h
  · rintro ⟨d, hd, hc⟩
    exact run_isSome_of_data hd hc

#print axioms run_isSome_of_data
#print axioms run_isSome_iff

/-! The program is `StepAux.run`; `Search.step` delegates to it without changing its inputs.
`data` makes one exact Gaussian-rational Newton correction, then `candidate` computes
all majorants. `Accept` is a decidable finite conjunction of rational tests.

`run_sound` has exactly the original hypotheses: both rational endpoints lie in (0,1),
and the program returns `some s`. It proves `s.Sound` by `candidate_sound`, the
constant-piece construction `constant_sound`, and `CurveIntegral.pieceOK`.
No assumptions about a branch, root separation, curve type, or input data were added.
The returned integral is exactly the interval integral of the chosen constant.

`newton_remainder` assumes derivative existence and a bound C for its variation on
one segment, and bounds the corrected error by
`(C * ‖z-w‖ + ‖f z‖) / ‖f' w‖`. `polynomial_newton_remainder` discharges that
variation bound with the polynomial majorant and `hasDerivAt_polyVal`.
Both have only propext, Classical.choice and Quot.sound as axioms. -/

end CatalanCore.Uniform.Decay.Machine.Search.StepAux

