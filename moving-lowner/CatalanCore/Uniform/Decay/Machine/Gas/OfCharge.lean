module

public import CatalanCore.Uniform.Decay.Machine.Gas.OfCharge.Equations

@[expose] public section

/-!
# Curves defined by their charge on identity planes

`Curve.ofCharge_equations` supplies all three equations from the prescribed mass,
identity maps, `u = Φ - ℓ`, and a ball majorant for the plane charges.
`Curve.ofCharge_integrable`, `Curve.ofCharge_continuousOff`, and
`Curve.ofCharge_ball` supply the first three regularity fields. In fact
`Curve.ofCharge_continuous` proves continuity everywhere.

Thus a construction supplies only its inequality, contour tails, bounded sites,
deficit and opposite-charge separation. None of these results depends on a design.
-/
