module
public import CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMixedPartition.Contour
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMixedPartition
open MeasureTheory FarFactor
open scoped ENNReal BigOperators Classical

 theorem lintegral_atoms (A : Finset Site) (f : Site → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s,f s ∂(∑ a∈A,Measure.dirac a))=∑ a∈A,f a := by
  have he : (∑ a∈A,Measure.dirac a)=Measure.sum (fun a : A=>Measure.dirac (a:Site)) := by
    rw [Measure.sum_fintype]
    exact (Finset.sum_coe_sort A (fun a : Site=>Measure.dirac a)).symm
  rw [he,lintegral_sum_measure,tsum_fintype]
  simp_rw [lintegral_dirac' _ hf]
  exact Finset.sum_coe_sort A f

/-- A polynomial weight bounded on every added atom costs a fixed extra
one-particle factor, regardless of the number of atoms. -/
theorem polynomial_add_atoms (μ : Measure Site) (V : ℂ → ℝ) (hV : Continuous V)
    (n p : ℕ) (B R : ℝ) (hB : 0≤B) (hR : 0≤R)
    (A : Finset Site) (hA : ∀ a∈A,‖a.1‖≤R) (P : Polynomial ℂ)
    (hp : (∫⁻ s,ENNReal.ofReal ((1+‖s.1‖)^p*polynomialField V n P s.1) ∂μ)≤
      ENNReal.ofReal B*∫⁻ s,ENNReal.ofReal (polynomialField V n P s.1) ∂μ) :
    (∫⁻ s,ENNReal.ofReal ((1+‖s.1‖)^p*polynomialField V n P s.1)
      ∂(μ+∑ a∈A,Measure.dirac a))≤
      ENNReal.ofReal (B+(1+R)^p)*
        ∫⁻ s,ENNReal.ofReal (polynomialField V n P s.1) ∂(μ+∑ a∈A,Measure.dirac a) := by
  let L : ℝ := (1+R)^p
  have hL : 0≤L := by dsimp [L];positivity
  let f (s : Site) := ENNReal.ofReal (polynomialField V n P s.1)
  let g (s : Site) := ENNReal.ofReal ((1+‖s.1‖)^p*polynomialField V n P s.1)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((polynomialField_continuous V hV n P).measurable.comp measurable_fst)
  have hg : Measurable g := by
    dsimp [g]
    apply ENNReal.measurable_ofReal.comp
    exact ((measurable_const.add measurable_fst.norm).pow_const p).mul
      ((polynomialField_continuous V hV n P).measurable.comp measurable_fst)
  have hpoint (a : Site) (ha : a∈A) : g a≤ENNReal.ofReal L*f a := by
    dsimp [g,f]
    rw [ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul _ le_rfl bot_le bot_le
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (by positivity) (by linarith [hA a ha]) _
  have hatoms : (∫⁻ s,g s ∂(∑ a∈A,Measure.dirac a))≤
      ENNReal.ofReal L*∫⁻ s,f s ∂(∑ a∈A,Measure.dirac a) := by
    rw [lintegral_atoms A g hg,lintegral_atoms A f hf,Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hBB : ENNReal.ofReal B≤ENNReal.ofReal (B+L) := ENNReal.ofReal_le_ofReal (by linarith)
  have hLL : ENNReal.ofReal L≤ENNReal.ofReal (B+L) := ENNReal.ofReal_le_ofReal (by linarith)
  change (∫⁻ s,g s ∂(μ+∑ a∈A,Measure.dirac a))≤ENNReal.ofReal (B+L)*∫⁻ s,f s ∂(μ+∑ a∈A,Measure.dirac a)
  rw [lintegral_add_measure,lintegral_add_measure,mul_add]
  exact add_le_add (hp.trans (mul_le_mul hBB le_rfl bot_le bot_le))
    (hatoms.trans (mul_le_mul hLL le_rfl bot_le bot_le))

#print axioms polynomial_add_atoms
end CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMixedPartition
