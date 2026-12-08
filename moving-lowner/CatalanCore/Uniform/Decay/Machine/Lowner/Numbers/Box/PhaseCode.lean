module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Checks

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.CurveSign

/-- A quarter-pi window around a proposed half-integer phase code. All tests
are rational; the enclosed pi value is shared between every row. -/
def phaseCodeCheck (theta pi : RatInterval) (k : ℤ) : Bool :=
  (theta.add (pi.scale (1/4-(k : ℚ)/2))).strictPositive &&
    ((pi.scale (1/4+(k : ℚ)/2)).add (theta.scale (-1))).strictPositive

 theorem phaseCodeCheck_sound (theta pi : RatInterval) (k : ℤ) {t : ℝ}
    (ht : theta.Contains t) (hp : pi.Contains Real.pi)
    (hdiscrete : ∃ m : ℤ,t=(m : ℝ)*Real.pi/2) (hcheck : phaseCodeCheck theta pi k= true) :
    t=(k : ℝ)*Real.pi/2 := by
  obtain ⟨m,hm⟩ := hdiscrete
  have hc : (theta.add (pi.scale (1/4-(k : ℚ)/2))).strictPositive=true ∧
      ((pi.scale (1/4+(k : ℚ)/2)).add (theta.scale (-1))).strictPositive=true := by
    simpa only [phaseCodeCheck,Bool.and_eq_true] using hcheck
  have hl := RatInterval.pos_of_strictPositive hc.1 (RatInterval.contains_add ht (RatInterval.contains_scale hp (1/4-(k : ℚ)/2)))
  have hr := RatInterval.pos_of_strictPositive hc.2 (RatInterval.contains_add (RatInterval.contains_scale hp (1/4+(k : ℚ)/2)) (RatInterval.contains_scale ht (-1)))
  push_cast at hl hr
  have hmk : (m : ℝ)<(k : ℝ)+1 := by
    by_contra hn
    have hx : 0≤(m : ℝ)-(k : ℝ)-1 := by linarith
    have hxpi := mul_nonneg hx Real.pi_pos.le
    rw [hm] at hr
    nlinarith [Real.pi_pos]
  have hkm : (k : ℝ)<(m : ℝ)+1 := by
    by_contra hn
    have hx : 0≤(k : ℝ)-(m : ℝ)-1 := by linarith
    have hxpi := mul_nonneg hx Real.pi_pos.le
    rw [hm] at hl
    nlinarith [Real.pi_pos]
  have hmi : m< k+1 := by exact_mod_cast hmk
  have hki : k< m+1 := by exact_mod_cast hkm
  have he : m= k := by omega
  simpa only [he] using hm

#print axioms phaseCodeCheck_sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box


