module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RealBranchChange

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

noncomputable def positivePushforward (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  (outerReal u / realRoot u) • F (outerReal u) +
    (innerReal u / realRoot u) • F (innerReal u)

theorem integrableOn_outerReal {F : ℝ → ℂ} (hF : IntegrableOn F (Ioi (1 : ℝ))) :
    IntegrableOn (fun u => (outerReal u / realRoot u) • F (outerReal u)) (Ioi (1 : ℝ)) := by
  have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hasDerivAt_outerReal hu).hasDerivWithinAt) injOn_outerReal F)
  rw [image_outerReal] at hh
  apply (hh.mp hF).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [abs_of_pos (div_pos (lt_trans zero_lt_one (outerReal_gt_one hu)) (realRoot_pos hu))]

theorem integrableOn_innerReal {F : ℝ → ℂ} (hF : IntegrableOn F (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun u => (innerReal u / realRoot u) • F (innerReal u)) (Ioi (1 : ℝ)) := by
  have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hasDerivAt_innerReal hu).hasDerivWithinAt) injOn_innerReal F)
  rw [image_innerReal] at hh
  apply (hh.mp hF).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [neg_div, abs_neg, abs_of_pos (div_pos (innerReal_mem hu).1 (realRoot_pos hu))]

theorem integrableOn_positivePushforward {F : ℝ → ℂ}
    (hF : IntegrableOn F (Ioi (0 : ℝ))) :
    IntegrableOn (positivePushforward F) (Ioi (1 : ℝ)) := by
  exact (integrableOn_outerReal (hF.mono_set (by intro z hz; exact lt_trans zero_lt_one hz))).add
    (integrableOn_innerReal (hF.mono_set (by intro z hz; exact hz.1)))

theorem integral_positivePushforward {F : ℝ → ℂ} (hF : IntegrableOn F (Ioi (0 : ℝ))) :
    (∫ z in Ioi (0 : ℝ), F z) = ∫ u in Ioi (1 : ℝ), positivePushforward F u := by
  have ho : IntegrableOn F (Ioi (1 : ℝ)) := hF.mono_set (by intro z hz; exact lt_trans zero_lt_one hz)
  have hi : IntegrableOn F (Ioc (0 : ℝ) 1) := hF.mono_set (by intro z hz; exact hz.1)
  have hii : IntegrableOn F (Ioo (0 : ℝ) 1) := hi.mono_set Ioo_subset_Ioc_self
  have hs : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := by
    ext z
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hz
      by_cases hz1 : z ≤ 1
      · exact Or.inl ⟨hz, hz1⟩
      · exact Or.inr (lt_of_not_ge hz1)
    · rintro (hz | hz)
      · exact hz.1
      · exact lt_trans zero_lt_one hz
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [disjoint_left]
    intro z hz hz'
    exact (not_lt_of_ge hz.2) hz'
  rw [hs, setIntegral_union hd measurableSet_Ioi hi ho]
  rw [← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioo,
    integral_innerReal F, integral_outerReal F]
  unfold positivePushforward
  rw [integral_add (integrableOn_outerReal ho) (integrableOn_innerReal hii)]
  exact add_comm _ _

#print axioms integral_positivePushforward

end CatalanCore.Uniform.Decay.Machine.RH.Beta
