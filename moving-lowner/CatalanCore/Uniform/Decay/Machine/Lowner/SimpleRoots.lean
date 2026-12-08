module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleExists
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Root
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Row2Instance
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root
@[expose] public section

/-! The class D rows of the simple shape, rows 2, 11 and 15: the irrationality
measures, with no hypothesis. -/

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots

open Set Filter Polynomial
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.UR
open Row2.Numbers

theorem row2_shape (v : Values) (hv : AlgebraicN1 v) (hb : Box v) :
    Simple.Shape Simple.Rows.row2 ⟨v.s,v.v,v.A,v.xi,v.eta⟩ := by
  have hfac : ∀ z : ℝ, n v.v z ^ 2 - p z ^ 2 * q z =
      v.A*(z-v.s)^2*((z-v.xi)^2+v.eta^2) := by
    intro z
    have h := congrArg (fun r : ℝ[X] => r.eval z) hv.factor
    simpa [numerator, energy, n, p, q] using h
  refine ⟨hfac,hv.A_pos,hv.eta_pos,hv.s_pos,hv.s_lt,?_⟩
  change n v.v v.s = -p v.s * Real.sqrt (q v.s)
  have hs0 := hv.s_pos
  have hs1 := hv.s_lt
  have hse : v.s < (e : ℝ) := hs1.trans (by norm_num [e, c])
  have hp : 0 < p v.s := by
    unfold p
    exact mul_pos (sq_pos_of_pos hs0) (add_pos hs0 (by norm_num [g]))
  have hq : 0 < q v.s := mul_pos_of_neg_of_neg (sub_neg.mpr hs1) (sub_neg.mpr hse)
  have hn : n v.v v.s < 0 := by
    have hvv := hb.2.1.2
    have hl : (798 / 1000 : ℝ) ≤ v.s := le_trans (by norm_num [sLo]) hb.1.1
    have hu : v.s ≤ (799 / 1000 : ℝ) := hb.1.2.trans (by norm_num [sHi])
    have hp4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 798 / 1000) hl 4
    have hp3 := pow_le_pow_left₀ hs0.le hu 3
    have hp2 := pow_le_pow_left₀ hs0.le hu 2
    have hk := mul_le_mul_of_nonneg_left hp3 (show (0 : ℝ) ≤ k by norm_num [k, a, c, g])
    have hb' := mul_le_mul_of_nonneg_left hp2 (show (0 : ℝ) ≤ b by norm_num [b, a, c, g])
    have hd := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ d by norm_num [d, a, c, g])
    have hnum : -(798 / 1000 : ℝ) ^ 4 + (k : ℝ) * (799 / 1000) ^ 3 +
        (b : ℝ) * (799 / 1000) ^ 2 + (d : ℝ) * (799 / 1000) + vHi < 0 := by
      norm_num [k, a, c, g, b, d, vHi]
    unfold n
    linarith
  have he : n v.v v.s ^ 2 = p v.s ^ 2 * q v.s := by
    apply sub_eq_zero.mp
    simpa using hfac v.s
  have hsq : n v.v v.s ^ 2 = (p v.s * Real.sqrt (q v.s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le]
    exact he
  have hmul : (n v.v v.s + p v.s * Real.sqrt (q v.s)) *
      (n v.v v.s - p v.s * Real.sqrt (q v.s)) = 0 := by nlinarith
  have hpos := mul_pos hp (Real.sqrt_pos.mpr hq)
  rcases mul_eq_zero.mp hmul with h | h <;> linarith

theorem row2_pilot (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    Nonempty (Row2.Root.PilotCurve (Row2.Root.design s hs)) := by
  refine Row2.Curve.exists_pilot s hs ?_
  intro v j hn hb hU _ hh
  obtain ⟨P⟩ := LownerSheet.exists_simple_physical Simple.Rows.row2 (Row2.Root.design s hs)
    ⟨v.s,v.v,v.A,v.xi,v.eta⟩ (j := j) (Simple.Rows.row2_design s hs)
    (row2_shape v hn.toAlgebraicN1 hb) (fun t ht => negative_right hb.2.1.2 ht)
    hn.j_lt hU hh
  exact ⟨{
    σ := P.charge
    b := P.b
    A := P.A
    ball := P.ball
    mass := P.mass
    symmetric := P.symmetric
    K := P.supportSet
    freeArc := P.freeArc
    support := P.support
    zero := P.zero
    boundary := P.boundary
    arc := {
      a := P.arc.a
      b := P.arc.b
      le := P.arc.le
      lift := P.arc.lift
      dLift := P.arc.dLift
      measurable := P.arc.measurable
      continuous := P.arc.continuous
      closed := P.arc.closed
      upper := P.arc.upper
      derivative := P.arc.derivative
      start := P.arc.start
      tip := P.arc.tip
      moments := P.arc.moments
      potential_continuous := P.arc.W_continuous
      potential_derivative := P.arc.W_derivative
      projection_nonneg := P.arc.nonnegative }
    charge := P.decomposition
    arc_zero := P.arc_zero
    real_trace := P.real_trace
    probe_max := P.probe_max }⟩

/-- Row 2: `μ(L(2,χ₋₃) + π²/9) ≤ 8.649`. -/
theorem row2_third_measure : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
    (q : ℝ)^(-(8.649 : ℝ)) < |(CatalanFrames.P6.chi3L2 + Real.pi^2/9) - (p : ℝ)/q| :=
  Row2.Root.third_measure_of_curve (row2_pilot _ _)

/-- Row 2: `μ(L(2,χ₋₃) - π²/9) ≤ 8.649`. -/
theorem row2_twoThirds_measure : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
    (q : ℝ)^(-(8.649 : ℝ)) < |(CatalanFrames.P6.chi3L2 - Real.pi^2/9) - (p : ℝ)/q| :=
  Row2.Root.twoThirds_measure_of_curve (row2_pilot _ _)

theorem builder (p : Simple.Parameters) (b : Simple.RootBracket p) (r : Simple.CoordinateRanges)
    (d : Simple.ValueData) (t : Simple.ValueTargets) (D : ClassDRationalDesign)
    (hd : Simple.DesignData p D) : Simple.PhysicalBuilder p b r d t D := fun v _ h =>
  LownerSheet.exists_simple_physical p D v hd h.shape h.negative h.junction_left
    h.junction_zero h.height

/-- Row 11: `μ(ψ'(a/7) - ζ(2)) ≤ 43.937`. -/
theorem row11_measure (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6) : ∀ᶠ q : ℕ in atTop, ∀ n : ℤ,
    (q:ℝ)^(-(43.937:ℝ)) <
      |(hurwitzTail2 ((a:ℚ)/7)-CatalanCore.Uniform.Zeta2FirstTale.zeta2)-(n:ℝ)/q| :=
  Simple.Rows.row11_measure a ha hb (builder _ _ _ _ _ _ (Simple.Rows.row11_design a ha hb))

/-- Row 15: `μ(G + 5π²/48) ≤ 18.856`. -/
theorem row15_quarter_measure : ∀ᶠ q : ℕ in atTop, ∀ n : ℤ, (q:ℝ)^(-(18.856:ℝ)) <
    |(CatalanLambda.Decay.catalanG+5*Real.pi^2/48)-(n:ℝ)/q| :=
  Simple.Rows.row15Quarter_measure (builder _ _ _ _ _ _ (Simple.Rows.row15_design _ _))

/-- Row 15: `μ(G - 5π²/48) ≤ 18.856`. -/
theorem row15_threeQuarters_measure : ∀ᶠ q : ℕ in atTop, ∀ n : ℤ, (q:ℝ)^(-(18.856:ℝ)) <
    |(CatalanLambda.Decay.catalanG-5*Real.pi^2/48)-(n:ℝ)/q| :=
  Simple.Rows.row15ThreeQuarters_measure (builder _ _ _ _ _ _ (Simple.Rows.row15_design _ _))

#print axioms row2_third_measure
#print axioms row2_twoThirds_measure
#print axioms row11_measure
#print axioms row15_quarter_measure
#print axioms row15_threeQuarters_measure

end CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots
