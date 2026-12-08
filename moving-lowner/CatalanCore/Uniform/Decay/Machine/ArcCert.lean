module

public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!# The certificate of one free arc (df04-bind, 6 Dec arc redesign)

Plain data, no imports: `TrialForm` carries it; `TrialArc` checks it. -/
namespace CatalanCore.Uniform.Decay.Machine

/-- The certificate of one free arc, all in fixed point at the scale of `arcScale` (centres are
`(re, im) / arcScale`). The arc is the solution of the arc ODE on `[0, len]` started at a point `(z0, y, Θ)`
of the surface with `y` in the disc `(y0, r0)` and `Θ` in the disc `(t0, r0)`; the whole solution stays in
the tube of radius `rK` around `(z0, y0, t0)`, on which the field is bounded and `Θ`, `P_y` and the
denominator of `F''` do not vanish; `dir` is a direction `e` with `Im (e Θ) > 0` on the tube (the arc is
then a graph over the direction `e`, hence simple). Checked by `ArcCert.check`. -/
structure ArcCert where
  z0 : Int × Int
  y0 : Int × Int
  t0 : Int × Int
  rK : Nat
  r0 : Nat
  len : ℚ
  dir : Int × Int

instance : Inhabited ArcCert := ⟨⟨(0, 0), (0, 0), (0, 0), 0, 0, 0, (0, 0)⟩⟩

end CatalanCore.Uniform.Decay.Machine
