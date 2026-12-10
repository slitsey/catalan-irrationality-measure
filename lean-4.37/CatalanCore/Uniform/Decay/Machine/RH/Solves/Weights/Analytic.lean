module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.AnalyticFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Relative

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open Filter Topology Set CatalanMeasure.Parametric

theorem rowVector_analytic_ne (l : ℂ → ℂ) (x : ℂ)
    (hl : AnalyticAt ℂ l x ∧ l x ≠ 0) (a : Fin 4) :
    AnalyticAt ℂ (fun z => (![ -(l z)⁻¹, 1, l z, 1] : Fin 4 → ℂ) a) x ∧
      (![ -(l x)⁻¹, 1, l x, 1] : Fin 4 → ℂ) a ≠ 0 := by
  fin_cases a
  · simpa using analytic_ne_neg (analytic_ne_inv hl)
  · simpa using analytic_ne_const 1 x one_ne_zero
  · simpa using hl
  · simpa using analytic_ne_const 1 x one_ne_zero

theorem freeVector_analytic_ne (κ x : ℂ) (hκ : κ ≠ 0) (a : Fin 4) :
    AnalyticAt ℂ (fun _ : ℂ => (![κ⁻¹ ^ 2, 1, κ ^ 2, 1] : Fin 4 → ℂ) a) x ∧
      (![κ⁻¹ ^ 2, 1, κ ^ 2, 1] : Fin 4 → ℂ) a ≠ 0 := by
  fin_cases a
  · simpa using analytic_ne_const (κ⁻¹ ^ 2) x (pow_ne_zero 2 (inv_ne_zero hκ))
  · simpa using analytic_ne_const 1 x one_ne_zero
  · simpa using analytic_ne_const (κ ^ 2) x (pow_ne_zero 2 hκ)
  · simpa using analytic_ne_const 1 x one_ne_zero

theorem saturatedVector_analytic_ne (κ : ℂ) (d0 d1 : ℂ → ℂ) (x : ℂ) (hκ : κ ≠ 0)
    (h0 : AnalyticAt ℂ d0 x ∧ d0 x ≠ 0) (h1 : AnalyticAt ℂ d1 x ∧ d1 x ≠ 0) (a : Fin 4) :
    AnalyticAt ℂ (fun z => (![κ⁻¹ ^ 2 * d1 z / d0 z, -d0 z / d1 z, κ ^ 2, 1] : Fin 4 → ℂ) a) x ∧
      (![κ⁻¹ ^ 2 * d1 x / d0 x, -d0 x / d1 x, κ ^ 2, 1] : Fin 4 → ℂ) a ≠ 0 := by
  fin_cases a
  · simpa using analytic_ne_div
      (analytic_ne_mul (analytic_ne_const (κ⁻¹ ^ 2) x (pow_ne_zero 2 (inv_ne_zero hκ))) h1) h0
  · simpa using analytic_ne_div (analytic_ne_neg h0) h1
  · simpa using analytic_ne_const (κ ^ 2) x (pow_ne_zero 2 hκ)
  · simpa using analytic_ne_const 1 x one_ne_zero

theorem columnVector_analytic_ne (κ : ℂ) (b : ℂ → ℂ) (x : ℂ) (hκ : κ ≠ 0)
    (hb : AnalyticAt ℂ b x ∧ b x ≠ 0) (a : Fin 4) :
    AnalyticAt ℂ (fun z => (![κ⁻¹ ^ 2, 1, -κ / b z, κ * b z] : Fin 4 → ℂ) a) x ∧
      (![κ⁻¹ ^ 2, 1, -κ / b x, κ * b x] : Fin 4 → ℂ) a ≠ 0 := by
  fin_cases a
  · simpa using analytic_ne_const (κ⁻¹ ^ 2) x (pow_ne_zero 2 (inv_ne_zero hκ))
  · simpa using analytic_ne_const 1 x one_ne_zero
  · simpa using analytic_ne_div (analytic_ne_const (-κ) x (neg_ne_zero.mpr hκ)) hb
  · simpa using analytic_ne_mul (analytic_ne_const κ x hκ) hb

theorem real_point_ne (x : ℝ) (h0 : x ≠ 0) (h1 : x ≠ 1) (hn : x ≠ -1) :
    (x : ℂ) ≠ 0 ∧ (x : ℂ) ≠ 1 ∧ (x : ℂ) ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast h0
  · exact_mod_cast h1
  · intro h
    apply hn
    have hh := congrArg Complex.re h
    simpa using hh

/-- The actual physical weights are analytic and nonzero on every open interval. -/
theorem weights_analytic_proof (e : Ends) (P : Parameters) (o : Offset P) (parity : Fin 2)
    (κ t : ℂ) (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) :
    ∀ I, ∀ x ∈ e.interval I, ∀ a,
      AnalyticAt ℂ (weights P o parity κ t I a) x ∧ weights P o parity κ t I a x ≠ 0 := by
  have hκ0 := ne_zero_of_norm_eq_one hκ
  have ht0 := ne_zero_of_norm_eq_one ht
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  intro I x hx a
  unfold weights
  fin_cases I
  · fin_cases a <;> simpa [weights] using analytic_ne_const 1 (x : ℂ) one_ne_zero
  · change e.uL < x ∧ x < -1 at hx
    obtain ⟨hx0, hx1, hxn⟩ := real_point_ne x (by intro h; linarith [hx.2])
      (by intro h; linarith [hx.2]) (ne_of_lt hx.2)
    have hl := (rowBand_analytic_ne P o parity t ht0 x (Or.inl hx.2) hx0 hx1 hxn).1
    simpa [weights] using rowVector_analytic_ne _ (x : ℂ) hl a
  · change -1 < x ∧ x < e.cb at hx
    obtain ⟨hx0, hx1, hxn⟩ := real_point_ne x (by intro h; linarith [hx.2])
      (by intro h; linarith [hx.2]) (ne_of_gt hx.1)
    have hd0 := intervalOffsetRow_two_analytic_ne P o 0 x hx.1 (by linarith [hx.2]) hx0 hx1
    have hd1 := intervalOffsetRow_two_analytic_ne P o 1 x hx.1 (by linarith [hx.2]) hx0 hx1
    simpa [weights] using saturatedVector_analytic_ne κ _ _ (x : ℂ) hκ0 hd0 hd1 a
  · simpa [weights] using freeVector_analytic_ne κ (x : ℂ) hκ0 a
  · change e.s₁ < x ∧ x < e.s₂ at hx
    obtain ⟨hx0, hx1, hxn⟩ := real_point_ne x (by intro h; linarith [hx.1])
      (by intro h; linarith [hx.2]) (by intro h; linarith [hx.1])
    have hb := offsetColumn_analytic_ne P o hx0 hx1
    simpa [weights] using columnVector_analytic_ne κ _ (x : ℂ) hκ0 hb a
  · simpa [weights] using freeVector_analytic_ne κ (x : ℂ) hκ0 a
  · simpa [weights] using freeVector_analytic_ne κ (x : ℂ) hκ0 a
  · change e.m₁ < x ∧ x < e.m₂ at hx
    have hxpos : 1 < x := lt_trans h6 hx.1
    obtain ⟨hx0, hx1, hxn⟩ := real_point_ne x (by intro h; linarith)
      (ne_of_gt hxpos) (by intro h; linarith)
    have hr := (rowBand_analytic_ne P o parity t ht0 x (Or.inr hxpos) hx0 hx1 hxn).2
    simpa [weights] using rowVector_analytic_ne _ (x : ℂ) hr a
  · fin_cases a <;> simpa [weights] using analytic_ne_const 1 (x : ℂ) one_ne_zero

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

