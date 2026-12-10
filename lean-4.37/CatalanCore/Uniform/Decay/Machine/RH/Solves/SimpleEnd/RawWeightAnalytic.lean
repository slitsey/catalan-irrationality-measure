module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawCancellation
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set CatalanMeasure.Parametric

theorem rawRowWeight_analytic_ne (p : Beta.Tuple) (right : Bool) {t z : ℂ}
    (ht : t ≠ 0) (hs : AnalyticAt ℂ Beta.sq z) (hs0 : Beta.sq z ≠ 0)
    (h0 : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (rawRowWeight p t right) z ∧ rawRowWeight p t right z ≠ 0 := by
  have hc : (-(Real.pi*Complex.I)*(if right then t/2 else 1) : ℂ) ≠ 0 := by
    cases right <;> simp [ht,Real.pi_ne_zero]
  have hh := rowProduct_analytic_ne (p := p) hs h0 h1
  have ha : AnalyticAt ℂ (fun w =>
      (-(Real.pi*Complex.I)*(if right then t/2 else 1)/Beta.sq w)*Seams.rowProduct p w) z :=
    (analyticAt_const.div hs hs0).mul hh.1
  constructor
  · have he : rawRowWeight p t right = fun w =>
        (-(Real.pi*Complex.I)*(if right then t/2 else 1)/Beta.sq w)*Seams.rowProduct p w := by
      funext w
      exact rawRowWeight_factor p t w right
    rw [he]
    exact ha
  · rw [rawRowWeight_factor]
    exact mul_ne_zero (div_ne_zero hc hs0) hh.2

theorem rawOpeningWeight_analytic_ne (P : Parameters) (k : Fin 6) (j : ℕ) (o : Offset P) {t z : ℂ}
    (ht : t ≠ 0) (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hS : k = 0 ∨ k = 4 ∨ k = 5 → AnalyticAt ℂ Beta.sq z ∧ Beta.sq z ≠ 0) :
    AnalyticAt ℂ (rawOpeningWeight P k j t o) z ∧ rawOpeningWeight P k j t o z ≠ 0 := by
  change AnalyticAt ℂ (fun w => rawOpeningWeight P k j t o w) z ∧ _
  by_cases hL : k = 0
  · have hs := hS (Or.inl hL)
    simpa only [rawOpeningWeight,hL,ite_true] using rawRowWeight_analytic_ne (Beta.tuple P j o) false ht hs.1 hs.2 h0 h1
  by_cases hR : k = 4 ∨ k = 5
  · have hs := hS (Or.inr hR)
    simpa only [rawOpeningWeight,hL,hR,ite_false,ite_true] using rawRowWeight_analytic_ne (Beta.tuple P j o) true ht hs.1 hs.2 h0 h1
  · simpa only [rawOpeningWeight,hL,hR,ite_false] using columnProduct_analytic_ne (p := Beta.tuple P j o) h0 h1

theorem row_root_common_disc {P : Parameters} (C : Curve P) (k : Fin 6) :
    ∃ r > (0 : ℝ), ∀ z ∈ Metric.ball (endpointCentre C k : ℂ) r,
      k = 0 ∨ k = 4 ∨ k = 5 → AnalyticAt ℂ Beta.sq z ∧ Beta.sq z ≠ 0 := by
  by_cases hk : k = 0 ∨ k = 4 ∨ k = 5
  · have hext : endpointCentre C k < -1 ∨ 1 < endpointCentre C k := by
      rcases hk with rfl|rfl|rfl
      · exact Or.inl C.order.1
      · exact Or.inr C.order.2.2.2.2.2.2.1
      · exact Or.inr (C.order.2.2.2.2.2.2.1.trans C.order.2.2.2.2.2.2.2)
    have ha := Weights.sq_analyticAt_real (endpointCentre C k) hext
    obtain ⟨hm,_,h1⟩ := endpointCentre_regular C k
    have hn : Beta.sq (endpointCentre C k : ℂ) ≠ 0 := Weights.sq_ne_zero
      (by exact_mod_cast h1) (by exact_mod_cast hm)
    have he := ha.eventually_analyticAt.and (ha.continuousAt.eventually_ne hn)
    obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp he
    exact ⟨r,hr,fun z hz _ => hrs hz⟩
  · exact ⟨1,by norm_num,fun _ _ h => False.elim (hk h)⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
