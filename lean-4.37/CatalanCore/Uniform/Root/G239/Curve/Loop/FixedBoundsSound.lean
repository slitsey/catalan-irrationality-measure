module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.FixedBounds
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Affine

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem le_mul_upperQuotient (n d : ℕ) (hd : 0<d) : n≤d*upperQuotient n d := by
  by_cases hn : n=0
  · simp [hn,upperQuotient]
  · rw [upperQuotient,if_neg hn]
    have hr := Nat.mod_lt n hd
    have he := Nat.mod_add_div n d
    nlinarith

theorem div_le_upperQuotient (n d : ℕ) (hd : 0<d) :
    (n:ℝ)/(d:ℝ)≤(upperQuotient n d:ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).2
  have hh : n≤upperQuotient n d*d := by simpa only [Nat.mul_comm] using le_mul_upperQuotient n d hd
  exact_mod_cast hh

#print axioms le_mul_upperQuotient
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
