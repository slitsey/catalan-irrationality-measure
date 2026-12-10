module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.DoubleExtremal

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open CatalanCore.Uniform.Root.G239.Curve

 theorem quartic_real_common_root (b c d e : ℝ) (z : ℂ)
    (h : z^4+(b:ℂ)*z^3+(c:ℂ)*z^2+(d:ℂ)*z+(e:ℂ)=0)
    (hd : 4*z^3+3*(b:ℂ)*z^2+2*(c:ℂ)*z+(d:ℂ)=0)
    (hD : quarticSturmD b c d e≠0) :
    ∃ y : ℝ, z=(y:ℂ) ∧ y^4+b*y^3+c*y^2+d*y+e=0 ∧
      4*y^3+3*b*y^2+2*c*y+d=0 := by
  let D := quarticSturmD b c d e
  let E := quarticSturmE b c d e
  have hcD : (D:ℂ)≠0 := by exact_mod_cast hD
  have hh := quartic_common_root_linear (b:ℂ) (c:ℂ) (d:ℂ) (e:ℂ) z h hd
  have hDc : quarticSturmD (b:ℂ) (c:ℂ) (d:ℂ) (e:ℂ)=(D:ℂ) := by
    simp [D,quarticSturmD]
  have hEc : quarticSturmE (b:ℂ) (c:ℂ) (d:ℂ) (e:ℂ)=(E:ℂ) := by
    simp [E,quarticSturmE]
  rw [hDc,hEc] at hh
  have hz : z=((-E/D:ℝ):ℂ) := by
    push_cast
    apply (eq_div_iff hcD).mpr
    linear_combination hh
  refine ⟨-E/D,hz,?_,?_⟩
  · rw [hz] at h
    exact_mod_cast h
  · rw [hz] at hd
    exact_mod_cast hd

 theorem quartic_exists_extremal_double (b c d e σ : ℝ) (hσ : σ^2=1)
    (hz : ∃ z : ℂ, z^4+(b:ℂ)*z^3+(c:ℂ)*z^2+(d:ℂ)*z+(e:ℂ)=0 ∧
      4*z^3+3*(b:ℂ)*z^2+2*(c:ℂ)*z+(d:ℂ)=0)
    (hq : 0<6*(quarticSturmE b c d e)^2-3*b*(quarticSturmE b c d e)*(quarticSturmD b c d e)+c*(quarticSturmD b c d e)^2)
    (hs : 0<σ*(quarticSturmD b c d e)*(b*quarticSturmD b c d e-4*quarticSturmE b c d e)) :
    ∃ y : ℝ, y^4+b*y^3+c*y^2+d*y+e=0 ∧ 4*y^3+3*b*y^2+2*c*y+d=0 ∧
      ∀ r : ℝ, r^4+b*r^3+c*r^2+d*r+e=0 → σ*(r-y)≤0 := by
  obtain ⟨z,hz,hdz⟩ := hz
  have hD : quarticSturmD b c d e≠0 := by
    intro hh
    rw [hh,mul_zero,zero_mul] at hs
    exact (lt_irrefl 0) hs
  obtain ⟨y,hy,h,hd⟩ := quartic_real_common_root b c d e z hz hdz hD
  exact ⟨y,h,hd,quartic_double_extremal_sturm b c d e y σ hσ h hd hD hq hs⟩

#print axioms quartic_exists_extremal_double
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
