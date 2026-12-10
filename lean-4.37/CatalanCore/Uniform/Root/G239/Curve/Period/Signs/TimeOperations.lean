module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RootProgram
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ArithmeticMeaning
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def timeOperations (bases : Powers) : Operations (ℝ → ℂ) where
  constant := fun a den _ => GaussianInt.toComplex (⟨a.1,a.2⟩ : GaussianInt)/(den.value bases : ℂ)
  add := fun f g s => f s+g s
  neg := fun f s => -f s
  mul := fun f g s => f s*g s
  coordinate := fun s => (s : ℂ)-1/2
  normalize := id

def CoordinateCompatible (f : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
    (s : ℂ) = 1/2+(z+z⁻¹)/4 → f z = g s

theorem coordinate_operations_rel (bases : Powers) :
    (functionOperations bases).Relates (timeOperations bases) CoordinateCompatible where
  constant := by intros a den s hs z hz he; rfl
  add := by
    intro f g a b hf hg s hs z hz he
    exact congrArg₂ (·+·) (hf s hs z hz he) (hg s hs z hz he)
  neg := by
    intro f g hf s hs z hz he
    exact congrArg Neg.neg (hf s hs z hz he)
  mul := by
    intro f g a b hf hg s hs z hz he
    exact congrArg₂ (·*·) (hf s hs z hz he) (hg s hs z hz he)
  coordinate := by
    intro s hs z hz he
    change (z+z⁻¹)/4 = (s : ℂ)-1/2
    linear_combination -he
  normalize := fun hf => hf

noncomputable def seedCircle (scale : ℕ) (p : Kernel.Poly) (z : ℂ) : ℂ :=
  Packed.polyValue p z/(2*(scale : ℂ))
noncomputable def seedTime (scale : ℕ) (p : Kernel.Poly) (s : ℝ) : ℂ :=
  Packed.kernelFunction p 0 1 s/(2*(scale : ℂ))

theorem seed_compatible (scale : ℕ) (p : Kernel.Poly) (hp : p.valid = true) :
    CoordinateCompatible (seedCircle scale p) (seedTime scale p) := by
  intro s hs z hz he
  have hh := Packed.kernelFunction_coordinate p hp 0 1 (by norm_num) s z hz
    (by simpa using he)
  exact congrArg (fun v : ℂ => v/(2*(scale : ℂ))) hh

theorem seedTime_continuous (scale : ℕ) (p : Kernel.Poly) : Continuous (seedTime scale p) :=
  (Packed.kernelFunction_continuous p 0 1).div_const _

theorem realizes_seedCircle (bases : Powers) (width scale : ℕ) (ha : bases.a = 2)
    (hd : bases.d = scale) (p : Kernel.Poly) (hbits : p.bits = 0)
    (hw : 0 < width) (hp : p.valid = true) :
    Realizes bases width (Poly.input width p ⟨1,0,0,1⟩) (seedCircle scale p) := by
  apply (realizes_input bases width p ⟨1,0,0,1⟩ hw hp).congr
  intro z hz
  simp only [seedCircle,Packed.polyValue,hbits,pow_zero,div_one,Powers.value,
    ha,hd,pow_one,one_mul,mul_one]
  push_cast
  ring

#print axioms coordinate_operations_rel
#print axioms realizes_seedCircle
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
