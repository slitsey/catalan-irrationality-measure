module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.OnePair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Reconstruction

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem one_pair_fields {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 1 ∧ AnalyticAt ℂ b 1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 ≤ z.im →
        y 0 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z + b z * (z - 1) ^ (-1 / 2 : ℂ) ∧
        y 1 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z - b z * (z - 1) ^ (-1 / 2 : ℂ) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := e.order
  let R := min (1 - e.s₂) (min (e.m₁ - 1) (1 / 2))
  have hR : 0 < R := by dsimp [R]; exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hb : ρ < 1 - e.s₂ ∧ ρ < e.m₁ - 1 ∧ ρ < 1 / 2 := by simpa only [R, lt_min_iff] using hρR
  have ht0 := hy.mark_one 0
  have ht1 := hy.mark_one 1
  change Tendsto (fun z : ℂ => (z-1)*y 0 z) _ (𝓝 (((P.h0/P.n0 : ℝ)) : ℂ)) at ht0
  change Tendsto (fun z : ℂ => (z-1)*y 1 z) _ (𝓝 (((P.h0/P.n0 : ℝ)) : ℂ)) at ht1
  have hAv := pairAverage_residue ht0 ht1
  obtain ⟨a,ha,hea⟩ := poleAt_of_reflected_residue hρ (one_pairAverage_holo hy hb.1 hb.2.1 hb.2.2)
    (by simpa only [Complex.ofReal_one] using hAv) (by simpa only [Complex.ofReal_one] using hAv)
  have hCo := one_pairCoefficient_holo hy hb.1 hb.2.1 hb.2.2 true
  obtain ⟨b,hbA,heb⟩ := reflected_subpole_extension (e := (1 : ℝ)) (c := (1 : ℝ)) hρ (by norm_num : |(1 : ℝ)| = 1)
    (by simpa only [Complex.ofReal_one, one_mul] using hCo) (by simpa only [Complex.ofReal_one] using pairCoefficient_subpole_of_residues ht0 ht1)
  refine ⟨a,b,?_,?_,?_⟩
  · simpa only [Complex.ofReal_one] using ha
  · simpa only [Complex.ofReal_one] using hbA
  · have hea' : ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 ≤ z.im → pairAverage (y 0) (y 1) z = (P.h0/P.n0 : ℝ)/(z-1)+a z := by
      simpa only [Complex.ofReal_one] using hea
    have heb' : ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 ≤ z.im → pairCoefficient (y 0) (y 1) 1 true z = b z := by
      simpa only [Complex.ofReal_one] using heb
    filter_upwards [hea',heb',self_mem_nhdsWithin] with z hzA hzB hz him
    have hzne : z ≠ (1 : ℂ) := by simpa only [mem_compl_iff,mem_singleton_iff] using hz
    have he := pair_reconstruction (y 0) (y 1) 1 true hzne
    simpa only [ite_true, Complex.ofReal_one, hzA him, hzB him] using he

theorem one_fields {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    PoleAt 0 1 (y 2) ∧ PoleAt (-P.q0 / P.n0) 1 (y 3) ∧
      ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 1 ∧ AnalyticAt ℂ b 1 ∧ ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 ≤ z.im →
        y 0 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z + b z * (z - 1) ^ (-1 / 2 : ℂ) ∧
        y 1 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z - b z * (z - 1) ^ (-1 / 2 : ℂ) :=
  ⟨(one_spectator_poles hy).1, (one_spectator_poles hy).2, one_pair_fields hy⟩

#print axioms one_fields

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
