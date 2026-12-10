module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CurveRealization

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem curveRealizes_seed (bases : Powers) (width scale : ℕ) (ha : bases.a = 2)
    (hd : bases.d = scale) (p : Kernel.Poly) (hbits : p.bits = 0)
    (hw : 0 < width) (hp : p.valid = true) :
    CurveRealizes bases width (Poly.input width p ⟨1,0,0,1⟩) (seedTime scale p) :=
  ⟨seedCircle scale p,realizes_seedCircle bases width scale ha hd p hbits hw hp,
    seed_compatible scale p hp⟩

theorem seedTime_norm_bound (bases : Powers) (width scale : ℕ) (ha : bases.a = 2)
    (hd : bases.d = scale) (hscale : 0 < scale) (p : Kernel.Poly) (hbits : p.bits = 0)
    (hw : 0 < width) (hp : p.valid = true) (hcap : p.integerMass ≤ 3*scale)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖seedTime scale p s‖ ≤ 3/2 := by
  have hh := (curveRealizes_seed bases width scale ha hd p hbits hw hp).norm_le_cap hs
  simp only [Poly.input,Powers.value,ha,hd,pow_one,pow_zero,mul_one,one_mul] at hh
  have hb : (p.integerMass : ℝ) ≤ 3*(scale : ℝ) := by exact_mod_cast hcap
  have hS : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  apply hh.trans
  push_cast
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*(scale : ℝ))).mpr
  nlinarith

#print axioms seedTime_norm_bound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
