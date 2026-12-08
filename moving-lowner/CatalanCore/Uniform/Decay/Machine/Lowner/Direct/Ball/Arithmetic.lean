module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing

theorem Laurent.mass_nonneg (p : Laurent) : 0 ≤ p.mass := by
  unfold Laurent.mass
  positivity

theorem Laurent.eval_bound (p : Laurent) (u : ℂ) (hu : ‖u‖=1) :
    ‖p.eval u‖ ≤ (p.mass : ℝ) := by
  have hh := circuitMass_bound p.numerator u hu.le
  simpa only [Laurent.eval,Laurent.mass,norm_div,norm_pow,hu,one_pow,div_one,
    Complex.norm_ofNat,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using
    div_le_div_of_nonneg_right hh (show (0:ℝ) ≤ 2^p.bits by positivity)

theorem Laurent.mul_eval (p q : Laurent) (u : ℂ) :
    (p.mul q).eval u=p.eval u*q.eval u := by
  simp only [Laurent.mul,Laurent.eval,Circuit.evaluate,pow_add]
  ring

theorem Laurent.neg_eval (p : Laurent) (u : ℂ) :
    p.neg.eval u= -p.eval u := by
  simp [Laurent.neg,Laurent.eval,Circuit.evaluate,neg_div]

theorem Laurent.lift_eval (p : Laurent) (pole bits : ℕ) (hp : p.pole ≤ pole)
    (hb : p.bits ≤ bits) (u : ℂ) (hu : u≠0) :
    (p.lift pole bits).evaluate GaussianInt.toComplex u / (2^bits : ℂ) / u^pole = p.eval u := by
  have he : (2:ℂ)^bits=2^p.bits*2^(bits-p.bits) := by
    rw [←pow_add,Nat.add_sub_of_le hb]
  have hf : u^pole=u^p.pole*u^(pole-p.pole) := by
    rw [←pow_add,Nat.add_sub_of_le hp]
  simp only [Laurent.lift,Circuit.evaluate,map_natCast,Nat.cast_pow,Nat.cast_ofNat,Laurent.eval]
  rw [he,hf]
  field_simp
  simp only [map_pow,map_ofNat]
  ring

theorem Laurent.add_eval (p q : Laurent) (u : ℂ) (hu : u≠0) :
    (p.add q).eval u=p.eval u+q.eval u := by
  simp only [Laurent.add,Laurent.eval,Circuit.evaluate,add_div]
  rw [Laurent.lift_eval p _ _ (le_max_left _ _) (le_max_left _ _) u hu,
    Laurent.lift_eval q _ _ (le_max_right _ _) (le_max_right _ _) u hu]
  rfl

theorem Laurent.sub_eval (p q : Laurent) (u : ℂ) (hu : u≠0) :
    (p.sub q).eval u=p.eval u-q.eval u := by
  rw [Laurent.sub,Laurent.add_eval _ _ _ hu,Laurent.neg_eval,sub_eq_add_neg]

end CatalanCore.Uniform.Decay.Machine.Direct
