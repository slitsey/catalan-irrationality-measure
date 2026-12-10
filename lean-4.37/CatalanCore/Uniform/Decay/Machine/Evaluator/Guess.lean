module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Engine

@[expose] public section

/-! # Checked fast Newton start and step

The public `Guess.prepare`, `Guess.start`, `Guess.step`, `Guess.start_sound`,
and `Guess.step_sound` are supplied by `Guess.Engine`. Guesses remain untrusted;
the executable rational checks establish the unchanged public contracts. -/
