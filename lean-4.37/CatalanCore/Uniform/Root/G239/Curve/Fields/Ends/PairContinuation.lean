module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.HalfPower

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem sheet_pairCoefficient_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k l : Fin 4) (b : Bool)
    {a ρ c : ℝ} (hc : c ^ 2 = 1)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ → x ≠ a → ∃ I : Fin 9, x ∈ e.interval I ∧ x ≠ 0)
    (htrace : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ → x ≠ a →
      star (y k x - y l x) = (if x < a then -(c : ℂ) else (c : ℂ)) * (y k x - y l x)) :
    DifferentiableOn ℂ (reflectedPair (pairCoefficient (y k) (y l) a b)
      (fun z => (c : ℂ) * pairCoefficient (y k) (y l) a b z)) (ball (a : ℂ) ρ \ {(a : ℂ)}) := by
  have hf := pairCoefficient_holo a b (hy.y_holo k) (hy.y_holo l)
  have hg : DifferentiableOn ℂ (fun z => (c : ℂ) * pairCoefficient (y k) (y l) a b z) {z : ℂ | 0 < z.im} :=
    (differentiableOn_const (c : ℂ)).mul hf
  apply reflectedPair_holo hf hg
  intro x hx
  have hxa : x ≠ a := by intro hh; apply hx.2; simp [hh]
  obtain ⟨I,hIx,hx0⟩ := hreal x hx.1 hxa
  have hgermF : UpperGerm (y k) x := (hy.y_real I x hIx hx0 k).1
  have hgermG : UpperGerm (y l) x := (hy.y_real I x hIx hx0 l).1
  apply pairCoefficient_reflected_analytic b hxa hgermF hgermG hc
  have hnear : ∀ᶠ u : ℝ in 𝓝 x, (u : ℂ) ∈ ball (a : ℂ) ρ :=
    (isOpen_ball.preimage Complex.continuous_ofReal).mem_nhds hx.1
  filter_upwards [hnear,isOpen_ne.mem_nhds hxa] with u hu hua
  exact ⟨hua,htrace u hu hua⟩

theorem bounded_pair_form {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k l : Fin 4)
    {a ρ c A : ℝ} (hρ : 0 < ρ) (hc : |c| = 1)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ → x ≠ a →
      ∃ I : Fin 9, x ∈ e.interval I ∧ x ≠ 0 ∧ PairPreserved I k l)
    (htrace : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ → x ≠ a →
      star (y k x - y l x) = (if x < a then -(c : ℂ) else (c : ℂ)) * (y k x - y l x))
    (hb : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), ‖y k z‖ ≤ A ∧ ‖y l z‖ ≤ A) :
    ∃ F G : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ AnalyticAt ℂ G (a : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
        y k z = F z + G z * (z-a) ^ (1/2 : ℂ) ∧ y l z = F z - G z * (z-a) ^ (1/2 : ℂ) := by
  have hAv := pairAverage_reflected_holo hy k l (U := ball (a : ℂ) ρ \ {(a : ℂ)}) (fun x hx => by
    have hxa : x ≠ a := by intro hh; apply hx.2; simp [hh]
    exact hreal x hx.1 hxa)
  have hc2 : c ^ 2 = 1 := by nlinarith [sq_abs c]
  have hCo := sheet_pairCoefficient_holo hy k l false hc2
    (fun x hx hxa => by obtain ⟨I,hi,hx0,hp⟩ := hreal x hx hxa; exact ⟨I,hi,hx0⟩) htrace
  exact halfPower_form_of_bounded hρ hc hAv hCo hb

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
