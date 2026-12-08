module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Construction



@[expose] public section

/-!
The design-free positive level-arc theorem is `Lowner.Arc.exists_levelArc`.
Its inputs are a phase analytic in the upper half-plane, a cubic zero at the tip,
nonvanishing derivative on the positive imaginary level locus, and `Arc.Ends`:
three boundary ends, compact exhaustion, a limiting imaginary height at each end,
and local injectivity near each end. The ends may have finite or infinite height.

`Arc.LevelArc` records the interval, continuity, W(gamma(t)) = i*t, both endpoint
limits, and the limiting height. `Arc.LevelArc.map_injOn` proves simplicity;
`Arc.LevelArc.project_injOn` proves simplicity after the physical projection when
W is odd under the deck involution. No planar-separation theorem is imported.
-/

#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Arc.exists_levelArc
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Arc.LevelArc.project_injOn


