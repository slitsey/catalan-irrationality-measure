module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Algebra
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple

/-- The unsquared tangent equation selects the negative physical branch. -/
theorem tangent_equation (p : Parameters) (s : ℝ)
    (hc : p.cubic s = 0) (hq : 0 ≤ p.q s)
    (hn : 0 < p.np s) (hB : p.B s < 0) :
    2*Real.sqrt (p.q s)*p.np s+p.B s=0 := by
  have hs := Real.sq_sqrt hq
  have hsq := tangent_cubic p s
  rw [hc] at hsq
  have hpos : 0 ≤ 2*Real.sqrt (p.q s)*p.np s := by positivity
  have heq : (2*Real.sqrt (p.q s)*p.np s)^2 = (p.B s)^2 := by
    nlinarith [hs]
  nlinarith

/-- One exact factorization theorem for every row of the simple shape. -/
theorem shape_of_tangent (p : Parameters) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (hc : p.cubic s=0)
    (hq : 0 ≤ p.q s) (hn : 0 < p.np s) (hB : p.B s < 0)
    (hA : 0 < p.leading (p.constant s))
    (heta : 0 < p.etaSq s (p.constant s)) : Shape p (coordinates p s) := by
  let v := p.constant s
  have hN : p.N v s = -p.P s*Real.sqrt (p.q s) := by
    dsimp [v, Parameters.N, Parameters.constant]
    ring
  have htan := tangent_equation p s hc hq hn hB
  have h0 : p.N v s ^ 2-p.P s ^ 2*p.q s=0 := by
    rw [hN]
    nlinarith [Real.sq_sqrt hq]
  have h1 : 2*p.N v s*p.np s-p.P s*p.B s=0 := by
    rw [hN]
    linear_combination -p.P s*htan
  rw [discriminant_quartic] at h0
  rw [discriminant_derivative] at h1
  refine ⟨?_, hA, Real.sqrt_pos.2 heta, hs, hs1, hN⟩
  intro z
  change p.N v z ^ 2-p.P z ^ 2*p.q z =
    p.leading v*(z-s)^2*((z-p.xi s v)^2+(Real.sqrt (p.etaSq s v))^2)
  rw [Real.sq_sqrt (le_of_lt heta), discriminant_quartic,
    quartic_double_factor _ _ _ _ _ s z h0 h1,
    normalize_quadratic _ _ _ s z (ne_of_gt hA)]
  dsimp [Parameters.xi, Parameters.etaSq]
  ring

#print axioms shape_of_tangent
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple

