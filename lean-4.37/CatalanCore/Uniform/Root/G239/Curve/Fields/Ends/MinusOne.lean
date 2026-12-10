module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.MinusPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.MinusPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.NegativeLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Reconstruction

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem minus_one_fields {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    MeetAt (-1/2) (-1) (y 0) (y 2) ∧ PoleAt 0 (-1) (y 1) ∧ PoleAt 0 (-1) (y 3) := by
  obtain ⟨ρ,hρ,hAv,hCo,hRest⟩ := minus_one_reflections hy
  have ht (k : Fin 4) : Tendsto (fun z : ℂ => (z-((-1 : ℝ) : ℂ))*y k z)
      (𝓝[{z : ℂ | 0 < z.im}] ((-1 : ℝ) : ℂ)) (𝓝 0) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add] using minus_one_weighted_limit hy k
  have hPole (q : Fin 4) (hq : q = 1 ∨ q = 3) : PoleAt 0 (-1) (y q) :=
    poleAt_of_reflected_residue (e := (-1 : ℝ)) (c := 0) hρ
      (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hRest q hq) (ht q) (ht q)
  have hAvLim := pairAverage_residue (ht 0) (ht 2)
  obtain ⟨A,hA,heA⟩ := poleAt_of_reflected_residue (e := (-1 : ℝ)) (c := 0) hρ
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hAv) hAvLim hAvLim
  obtain ⟨B,hB,heB⟩ := reflected_subpole_extension (e := (-1 : ℝ)) (c := (1 : ℝ)) hρ
    (by norm_num : |(1 : ℝ)|=1)
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_one,one_mul] using hCo)
    (pairCoefficient_subpole_of_residues (ht 0) (ht 2))
  have hAc : AnalyticAt ℂ A (-1) := by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hA
  have hBc : AnalyticAt ℂ B (-1) := by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hB
  have he : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im →
      y 0 z = A z + B z * (z+1) ^ (-1/2 : ℂ) ∧ y 2 z = A z - B z * (z+1) ^ (-1/2 : ℂ) := by
    have heA' : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im → pairAverage (y 0) (y 2) z = A z := by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero,zero_div,zero_add] using heA
    have heB' : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im → pairCoefficient (y 0) (y 2) (-1) true z = B z := by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one] using heB
    filter_upwards [heA',heB',self_mem_nhdsWithin] with z hzA hzB hz him
    have hzne : z ≠ ((-1 : ℝ) : ℂ) := by
      simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_neg,Complex.ofReal_one] using hz
    have hh := pair_reconstruction (y 0) (y 2) (-1) true hzne
    simpa only [ite_true,Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add,hzA him,hzB him] using hh
  have hBn := minus_one_coefficient_ne_zero h hy hAc hBc he (hPole 1 (Or.inl rfl)) (hPole 3 (Or.inr rfl))
  refine ⟨⟨A,B,?_,?_,?_,?_⟩,hPole 1 (Or.inl rfl),hPole 3 (Or.inr rfl)⟩
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hAc
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hBc
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hBn
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add] using he

#print axioms minus_one_fields

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
