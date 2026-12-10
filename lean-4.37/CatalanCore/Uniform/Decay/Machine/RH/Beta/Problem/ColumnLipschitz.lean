module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.WeightedHolomorphic
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.OffRealExtension
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowOneLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LipschitzBound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Metric

noncomputable def rowCauchyExtension (p : Tuple) (t k : ℂ) (e : ℤ) : ℂ → ℂ :=
  extendFrom {z : ℂ | z.im ≠ 0} (rowCauchy p t k e)

theorem rowCauchyExtension_eq_real {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {s : ℝ} (hs : |s| < 1) :
    rowCauchyExtension p t k e (s : ℂ) = rowCauchy p t k e (s : ℂ) :=
  extendFrom_eq (dense_offReal _) ((analyticAt_rowCauchy_real hp t k e he he' hs).continuousAt.tendsto.mono_left inf_le_left)

theorem analyticOnNhd_rowCauchyExtension {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    AnalyticOnNhd ℂ (rowCauchyExtension p t k e) (ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  apply differentiableOn_offReal_extension (differentiableOn_rowCauchy hp t k e he he') isOpen_ball
  intro s hs
  have hs' : |s| < 1 := by simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hs
  exact ⟨rowCauchy p t k e, analyticAt_rowCauchy_real hp t k e he he' hs', Eventually.of_forall (fun z _ => rfl)⟩

theorem continuousOn_rowCauchyExtension {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    ContinuousOn (rowCauchyExtension p t k e)
      (closedBall (0 : ℂ) 1 ∩ {w : ℂ | (-1 / 2 : ℝ) ≤ w.re}) := by
  apply continuousOn_extendFrom (fun z _ => dense_offReal z)
  intro z hz
  by_cases hi : z.im = 0
  · have heq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hnorm : |z.re| ≤ 1 := by
      have hn : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz.1
      rw [heq] at hn
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hn
    by_cases h1 : z.re = 1
    · have hz1 : z = 1 := by rw [heq, h1]; simp
      subst z
      exact ⟨_, tendsto_rowCauchy_one hp t k e he he'⟩
    · have hrez : (-1 / 2 : ℝ) ≤ z.re := hz.2
      have hs : |z.re| < 1 := abs_lt.mpr ⟨by linarith,
        lt_of_le_of_ne ((le_abs_self _).trans hnorm) h1⟩
      refine ⟨rowCauchy p t k e z, ?_⟩
      rw [heq]
      exact (analyticAt_rowCauchy_real hp t k e he he' hs).continuousAt.tendsto.mono_left inf_le_left
  · exact ⟨rowCauchy p t k e z,
      (((differentiableOn_rowCauchy hp t k e he he') z hi).differentiableAt
        (isOpen_offReal.mem_nhds hi)).continuousAt.tendsto.mono_left inf_le_left⟩

theorem exists_lipschitz_columnDensity {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    ∃ L : NNReal, LipschitzOnWith L (columnDensity p t k e) (Icc (0 : ℝ) 1) := by
  let Q : Polynomial ℂ := Polynomial.X ^ p.b.toNat * (1 - Polynomial.X) ^ (p.q.toNat - 1)
  obtain ⟨L, hL⟩ := exists_lipschitz_weighted_polynomial
    (analyticOnNhd_rowCauchyExtension hp t k e he he')
    (continuousOn_rowCauchyExtension hp t k e he he') Q
  have hq : 1 ≤ p.q.toNat := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : columnDensity p t k e s =
      (1 - (s : ℂ)) * rowCauchyExtension p t k e (s : ℂ) * Q.eval (s : ℂ) := by
    by_cases hs1 : s = 1
    · subst s
      simp [columnDensity, Q, Nat.ne_of_gt hq]
    · have hs' : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], lt_of_le_of_ne hs.2 hs1⟩
      rw [rowCauchyExtension_eq_real hp t k e he he' hs']
      have hpow : (1 - (s : ℂ)) ^ p.q.toNat =
          (1 - (s : ℂ)) ^ (p.q.toNat - 1) * (1 - (s : ℂ)) := by
        have hn : p.q.toNat - 1 + 1 = p.q.toNat := by omega
        simpa only [hn] using pow_succ (1 - (s : ℂ)) (p.q.toNat - 1)
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one, columnDensity]
      push_cast
      rw [hpow]
      ring
  refine ⟨L, LipschitzOnWith.of_dist_le_mul (fun s hs u hu => ?_)⟩
  rw [heq s hs, heq u hu]
  exact hL.dist_le_mul s hs u hu

theorem columnDensity_endpoints {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ) :
    columnDensity p t k e 0 = 0 ∧ columnDensity p t k e 1 = 0 := by
  have hb : p.b.toNat ≠ 0 := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  have hq : p.q.toNat ≠ 0 := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  simp [columnDensity, hb, hq]

#print axioms exists_lipschitz_columnDensity

end CatalanCore.Uniform.Decay.Machine.RH.Beta
