module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryOuterSwaps
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Multiplicity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FinitePairProfile
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryNoRealPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_right_interlacing_impossible {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-a1 P,-beta P,0,-beta P] : Fin 4 → ℝ) k : ℂ)))
    (horder : ∀ x ∈ e.interval 6,
      (boundaryValue (r 2) x).re < (boundaryValue (r 3) x).re ∧
      (boundaryValue (r 3) x).re < (boundaryValue (r 0) x).re) : False := by
  classical
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have ha0 : e.m₁ ≠ 0 := by linarith
  have ha1 : e.m₁ ≠ 1 := ne_of_gt ho6
  have ham : e.m₁ ≠ -1 := by linarith
  choose L hroot hL using fun k => upper_root_end_limit h e.m₁ ha0 ha1 ham (r k)
    (hra k).continuousOn (hrq k)
  have hf := quartic_limit_factorization h e.m₁ r hrq hri L hL
  have hB (I : Fin 9) (hI : I=6 ∨ I=7) (k : Fin 4) :
      Tendsto (boundaryValue (r k)) (𝓝[e.interval I] e.m₁) (𝓝 (L k)) := by
    have hg (x : ℝ) (hx : x ∈ e.interval I) : HasUpperGerm (r k) x := by
      have hx0 : x ≠ 0 := by
        rcases hI with rfl|rfl
        · exact ne_of_gt (by linarith [hx.1] : 0 < x)
        · exact ne_of_gt (by linarith [hx.1] : 0 < x)
      exact exists_upper_boundary_germ h I hx hx0 (r k) (hra k) (hrq k)
    have ht := boundary_profile_limit (A := fun _ => 1) (S := e.interval I)
      (by simpa only [one_mul] using hL k) hg (fun _ _ => continuousAt_const)
    simpa only [one_mul] using ht
  haveI : NeBot (𝓝[e.interval 6] e.m₁) := right_nhdsWithin_Ioo_neBot ho6
  haveI : NeBot (𝓝[e.interval 7] e.m₁) := left_nhdsWithin_Ioo_neBot ho7
  have hreal (k : Fin 4) : (L k).im=0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hB 6 (Or.inl rfl) k))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1] : 0 < x)
    exact (boundary_all_real_of_count_four_core h r hra hrq hri 6 hx hx0
      (four_root_interval_away_node h 6 hx (by decide)) (by decide) k).symm
  have hstar : star (L 0)=L 2 := by
    apply tendsto_nhds_unique ((continuous_star.tendsto (L 0)).comp (hB 7 (Or.inr rfl) 0))
    apply (hB 7 (Or.inr rfl) 2).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hh := boundary_outer_interval_swap_core h hra hrq hri hinfty 7 (Or.inr rfl) hx 0
    rw [starRingEnd_apply] at hh
    change star (boundaryValue (r 0) x)=boundaryValue (r 2) x at hh
    exact hh.symm
  have hr0 : star (L 0)=L 0 := by apply Complex.ext <;> simp [hreal]
  have h02 : L 0=L 2 := hr0.symm.trans hstar
  have h23 : (L 2).re ≤ (L 3).re := by
    apply le_of_tendsto_of_tendsto
      (Complex.continuous_re.continuousAt.tendsto.comp (hB 6 (Or.inl rfl) 2))
      (Complex.continuous_re.continuousAt.tendsto.comp (hB 6 (Or.inl rfl) 3))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (horder x hx).1.le
  have h30 : (L 3).re ≤ (L 0).re := by
    apply le_of_tendsto_of_tendsto
      (Complex.continuous_re.continuousAt.tendsto.comp (hB 6 (Or.inl rfl) 3))
      (Complex.continuous_re.continuousAt.tendsto.comp (hB 6 (Or.inl rfl) 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (horder x hx).2.le
  have h03 : L 3=L 0 := by
    apply Complex.ext
    · exact le_antisymm h30 (by simpa only [h02] using h23)
    · simp only [hreal]
  have hA : (e.m₁ : ℂ)^3*((e.m₁ : ℂ)-1)^3*((e.m₁ : ℂ)+1) ≠ 0 := by
    have h0 : (e.m₁ : ℂ) ≠ 0 := by exact_mod_cast ha0
    have h1 : (e.m₁ : ℂ)-1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ha1
    have hm : (e.m₁ : ℂ)+1 ≠ 0 := by exact_mod_cast (show e.m₁+1 ≠ 0 by linarith)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) hm
  have hGy : d.Gy (L 0) e.m₁=0 := repeated_fiber_derivative hA L hf 0 2 (by decide) h02
  have hs := simple_end_second_nonzero_at_double h e.m₁ (by simp) (L 0) (hroot 0) hGy
  exact three_equal_factors_false L hf hs 0 2 3 (by decide) (by decide) (by decide) rfl h02.symm h03

#print axioms oneMatching_right_interlacing_impossible

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
