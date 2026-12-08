module
public import CatalanCore.Uniform.Decay.Machine.Lowner.DensityMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.RoundingSets
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped ENNReal BigOperators

theorem helperSite_valid (D : ClassDRationalDesign) (x : ℝ) (n : ℕ) (q : (GroupedResidueLabel D)) :
    (helperSite D x n q).2.1 < (helperCosets D++probeCosets D).length := by
  simpa only [helperSite,ep] using helperSlot_lt D 0 (groupedResidueHelper D q)

theorem helperSite_atomDensity (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ x : ℝ)
    (n : ℕ) (q : (GroupedResidueLabel D)) :
    atomDensity D pt ρ n (helperSite D x n q)=atomWeight D ρ n 0 (helperSite D x n q) :=
  atomDensity_eq D pt ρ n _ (by simp [helperSite]) (helperSite_valid D x n q)

theorem interior_helper_weight (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ x : ℝ)
    {n : ℕ} (hn : 0<n) (r : ℕ) (q : (GroupedResidueLabel D)) (hq : InteriorLabel D r ((n : ℝ)*x) q) :
    continuumDensity D pt n (helperSite D x n q)=atomWeight D ρ n 0 (helperSite D x n q) := by
  have hp := interior_helper_probe_zero D (fun _ => 0) x hn r q hq
  rw [configSite_helper_eq] at hp
  have him : (helperSite D x n q).1.im=0 := by simp [helperSite]
  rw [continuumDensity,atomWeight,fugMod_eq_one D 0 _ (helperSite_valid D x n q),one_mul,
    gasV_eq,gasA_eq D ρ pt 0 _ (helperSite_valid D x n q) him,hp]
  simp only [him,abs_zero,mul_zero,zero_add,add_zero]

theorem interiorHelperSites_weight (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ x : ℝ)
    {n : ℕ} (hn : 0<n) (r : ℕ) :
    ∀ a∈interiorHelperSites D r x n,continuumDensity D pt n a=atomWeight D ρ n 0 a := by
  classical
  intro a ha
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
  exact interior_helper_weight D pt ρ x hn r q (Finset.mem_filter.mp hq).2

noncomputable def regularGasMeasure (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (ρ : ℝ) (n r : ℕ) (x : ℝ) : Measure Site :=
  (reflectedContour γ).measure.withDensity (fun s => ENNReal.ofReal (continuumDensity D pt n s))+
    ∑ a∈interiorHelperSites D r x n,ENNReal.ofReal (atomWeight D ρ n 0 a) • Measure.dirac a

theorem weighted_config_decomposition (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) {n : ℕ} (hn : 0<n)
    (P : ClassDPhysicalPaths D) (r : ℕ) (x : ℝ) (hP : P.crossing=(n : ℝ)*x) :
    (configMeasure P r γ x n).withDensity (fun s => ENNReal.ofReal (mixedDensity D pt ρ n s)) =
      regularGasMeasure D pt γ ρ n r x+
        ∑ a∈badHelperSites D r x n,ENNReal.ofReal (atomWeight D ρ n 0 a) • Measure.dirac a := by
  classical
  rw [weighted_configMeasure D pt γ hΓ ρ n P r x,hP]
  simp_rw [configSite_helper_eq,helperSite_atomDensity D pt ρ x n]
  have hsum : (∑ q∈groupedResidueLabels D r ((n : ℝ)*x),
      ENNReal.ofReal (atomWeight D ρ n 0 (helperSite D x n q)) • Measure.dirac (helperSite D x n q)) =
      ∑ a∈allHelperSites D r x n,ENNReal.ofReal (atomWeight D ρ n 0 a) • Measure.dirac a := by
    rw [allHelperSites,Finset.sum_image (fun _ _ _ _ he => helperSite_injective D x hn he)]
  rw [hsum,allHelperSites_eq_union,Finset.sum_union (helperSites_disjoint D r x hn),regularGasMeasure]
  exact (add_assoc _ _ _).symm

theorem regularGasMeasure_eq_density (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (ρ x : ℝ) {n : ℕ} (hn : 0<n) (r : ℕ) :
    regularGasMeasure D pt γ ρ n r x =
      ((reflectedContour γ).measure+∑ a∈interiorHelperSites D r x n,Measure.dirac a).withDensity
        (fun s => ENNReal.ofReal (continuumDensity D pt n s)) := by
  rw [withDensity_add_measure,withDensity_finset_sum]
  unfold regularGasMeasure
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [dirac_withDensity,interiorHelperSites_weight D pt ρ x hn r a ha]

#print axioms weighted_config_decomposition
end CatalanCore.Uniform.Decay.Machine.Lowner
