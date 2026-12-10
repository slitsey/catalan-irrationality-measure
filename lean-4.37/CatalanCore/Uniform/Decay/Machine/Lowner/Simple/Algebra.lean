module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Defs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Parameters

/-- Squaring the tangent equation cancels all terms above degree three. -/
theorem tangent_cubic (p : Parameters) (s : ℝ) :
    p.B s ^ 2-4*p.q s*(p.np s)^2 = p.cubic s := by
  unfold B P q np cubic cubic0 cubic1 cubic2 cubic3 k b d a e
  push_cast
  ring

theorem discriminant_quartic (p : Parameters) (v z : ℝ) :
    p.N v z ^ 2-p.P z ^ 2*p.q z =
      p.leading v*z^4+p.third v*z^3+p.second v*z^2+p.first v*z+v^2 := by
  unfold N n0 P q leading third second first k b d a e
  push_cast
  ring

theorem discriminant_derivative (p : Parameters) (v z : ℝ) :
    2*p.N v z*p.np z-p.P z*p.B z =
      4*p.leading v*z^3+3*p.third v*z^2+2*p.second v*z+p.first v := by
  unfold N n0 B P q np leading third second first k b d a e
  push_cast
  ring

/-- A design-independent double-root division identity. -/
theorem quartic_double_factor (A B C D E s z : ℝ)
    (h0 : A*s^4+B*s^3+C*s^2+D*s+E=0)
    (h1 : 4*A*s^3+3*B*s^2+2*C*s+D=0) :
    A*z^4+B*z^3+C*z^2+D*z+E =
      (z-s)^2*(A*z^2+(B+2*A*s)*z+(C+2*B*s+3*A*s^2)) := by
  linear_combination h0+(z-s)*h1

theorem normalize_quadratic (A B C s z : ℝ) (hA : A ≠ 0) :
    A*z^2+(B+2*A*s)*z+(C+2*B*s+3*A*s^2) =
      A*((z-(-(B+2*A*s)/(2*A)))^2+
        ((C+2*B*s+3*A*s^2)/A-(-(B+2*A*s)/(2*A))^2)) := by
  field_simp [hA]
  <;> ring

#print axioms tangent_cubic
#print axioms quartic_double_factor
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple

