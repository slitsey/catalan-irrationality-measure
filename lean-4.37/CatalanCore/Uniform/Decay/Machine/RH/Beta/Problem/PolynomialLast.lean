module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnJump

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set MeasureTheory Bornology Matrix

noncomputable def polynomialLast {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (z : ℂ) : ℂ :=
  ∑ r : Fin p.n, x r * columnCauchy p t k ((r : ℤ) - p.g) z

theorem jump_fourth (p : Tuple) (t k : ℂ) (a : ℝ) (z : ℂ) (v : Fin 4 → ℂ) :
    (v ᵥ* jump p t k a z) 3 = v 3 +
      if 0 ≤ a ∧ a < 1 then v 2 * z ^ p.b * (1 - z) ^ p.q else 0 := by
  classical
  unfold jump
  split_ifs <;> simp_all [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring
  all_goals
    exfalso
    obtain ⟨h, h'⟩ := ‹0 ≤ a ∧ a < 1›
    linarith

theorem polynomialLast_holo {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) :
    DifferentiableOn ℂ (polynomialLast t k x) {z | z.im ≠ 0} := by
  change DifferentiableOn ℂ (fun z => ∑ r : Fin p.n, x r * columnCauchy p t k ((r : ℤ) - p.g) z) _
  apply DifferentiableOn.fun_sum
  intro r _
  exact (differentiableOn_columnCauchy hp t k _ (by omega)
    (by have hr := r.isLt; omega)).const_mul (x r)

theorem tendsto_polynomialLast_zero {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) :
    Tendsto (polynomialLast t k x) (cobounded ℂ) (𝓝 0) := by
  change Tendsto (fun z => ∑ r : Fin p.n, x r * columnCauchy p t k ((r : ℤ) - p.g) z) _ _
  simpa only [mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun (r : Fin p.n) _ =>
      (tendsto_columnCauchy_zero hp t k ((r : ℤ) - p.g) (by omega)
        (by have hr := r.isLt; omega)).const_mul (x r))

theorem polynomialLast_endpoint_pole_vanish {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * polynomialLast t k x z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun (r : Fin p.n) _ =>
    (columnCauchy_endpoint_pole_vanish hp t k ((r : ℤ) - p.g) (by omega)
      (by have hr := r.isLt; omega) hc).const_mul (x r))
  simp only [mul_zero, Finset.sum_const_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    change (∑ r : Fin p.n, x r * ((z - (c : ℂ)) * columnCauchy p t k ((r : ℤ) - p.g) z)) =
      (z - (c : ℂ)) * ∑ r : Fin p.n, x r * columnCauchy p t k ((r : ℤ) - p.g) z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring)

theorem polynomialLast_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ)
    {a : ℝ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → polynomialLast t k x z = F z) ∧
      (z.im < 0 → polynomialLast t k x z +
        (if 0 ≤ a ∧ a < 1 then polynomialCauchy t k x z * z ^ p.b * (1 - z) ^ p.q else 0) = F z) := by
  classical
  by_cases ha : 0 ≤ a ∧ a < 1
  · have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ha.1 (Ne.symm h0), ha.2⟩
    choose F hF hrel using (fun r : Fin p.n => columnCauchy_jump hp t k ((r : ℤ) - p.g)
      (by omega) (by have hr := r.isLt; omega) ha')
    refine ⟨fun z => ∑ r : Fin p.n, x r * F r z,
      Finset.univ.analyticAt_fun_sum (fun r _ => analyticAt_const.mul (hF r)), ?_⟩
    exact Eventually.of_forall (fun z => by
      constructor
      · intro hi
        unfold polynomialLast
        apply Finset.sum_congr rfl
        intro r _
        rw [(hrel r z).1 hi]
      · intro hi
        rw [if_pos ha]
        have hb : (p.b.toNat : ℤ) = p.b := Int.toNat_of_nonneg (by have hh := hp.2.2.2.1; omega)
        have hq : (p.q.toNat : ℤ) = p.q := Int.toNat_of_nonneg (by have hh := hp.2.2.2.2.1; omega)
        simp only [polynomialLast, polynomialCauchy, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        have hh := (hrel r z).2 hi
        unfold columnExtension at hh
        rw [← zpow_natCast, hb, ← zpow_natCast, hq] at hh
        linear_combination x r * hh)
  · have hout : a < 0 ∨ 1 < a := by rcases lt_or_ge a 0 with h | h; exact Or.inl h; exact Or.inr (by by_contra hh; apply ha; exact ⟨h, lt_of_le_of_ne (not_lt.mp hh) h1⟩)
    have hF : AnalyticAt ℂ (polynomialLast t k x) (a : ℂ) := by
      apply Finset.univ.analyticAt_fun_sum
      intro r _
      exact analyticAt_const.mul (analyticAt_columnCauchy_outside hp t k ((r : ℤ) - p.g)
        (by omega) (by have hr := r.isLt; omega) hout)
    refine ⟨polynomialLast t k x, hF, Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
    simp only [if_neg ha, add_zero]

#print axioms polynomialLast_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
