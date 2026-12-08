module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.SheetDisk
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing Lowner.Integrals Lowner.Numbers.Enclosures.Sheet

theorem circuit_map_evaluate (e : Circuit) (u : GaussianInt) :
    GaussianInt.toComplex (e.evaluate (RingHom.id _) u)=
      e.evaluate GaussianInt.toComplex (GaussianInt.toComplex u) := by
  induction e with
  | constant c => rfl
  | indeterminate => rfl
  | add a b ha hb => simp [Circuit.evaluate,map_add,ha,hb]
  | multiply a b ha hb => simp [Circuit.evaluate,map_mul,ha,hb]
  | power a k ha => simp [Circuit.evaluate,map_pow,ha]

def Laurent.pointI (p : Laurent) : ℚ×ℚ :=
  let i : GaussianInt := ⟨0,1⟩
  let value := (p.numerator.evaluate (RingHom.id _) i)*(-i)^p.pole
  ((value.re : ℚ)/2^p.bits,(value.im : ℚ)/2^p.bits)

theorem Laurent.eval_pointI (p : Laurent) :
    p.eval Complex.I=Coefficients.normalizer p.pointI := by
  have hi : GaussianInt.toComplex (⟨0,1⟩ : GaussianInt)=Complex.I := by
    simp [GaussianInt.toComplex_def']
  have he := circuit_map_evaluate p.numerator (⟨0,1⟩ : GaussianInt)
  rw [hi] at he
  simp only [Laurent.eval,div_eq_mul_inv,inv_pow,Complex.inv_I]
  rw [←he]
  simp only [Laurent.pointI,Coefficients.normalizer,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_ofNat]
  have hq (g : GaussianInt) : (g.re : ℂ)/(2^p.bits : ℂ)+
      (g.im : ℂ)/(2^p.bits : ℂ)*Complex.I=GaussianInt.toComplex g/(2^p.bits : ℂ) := by
    rw [GaussianInt.toComplex_def]
    push_cast
    ring
  rw [hq]
  simp only [map_mul,map_pow,map_neg,hi]
  have hI : (Complex.I^p.pole)⁻¹=(-Complex.I)^p.pole := by rw [←inv_pow,Complex.inv_I]
  rw [hI]
  ring

def Ball.pointI (p : Ball) : Disk := ⟨p.poly.pointI,p.rad⟩

theorem Ball.pointI_contains (p : Ball) (z : ℂ) (hz : p.Contains Complex.I z) :
    p.pointI.Contains z := by
  change ‖z-Coefficients.normalizer p.poly.pointI‖ ≤ (p.rad : ℝ)
  rw [←Laurent.eval_pointI]
  exact hz

#print axioms Laurent.eval_pointI
#print axioms Ball.pointI_contains
end CatalanCore.Uniform.Decay.Machine.Direct
