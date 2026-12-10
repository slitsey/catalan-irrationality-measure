module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatching

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.lower_matching_disc {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ∀ o : Offset P,
      ∀ z ∈ ball (endpointCentre C k : ℂ) r, z.im < 0 →
        expectedLowerRaw E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ =
          airyApproximation P D k E.f j (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z := by
  have he : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), k = 1 →
      -1 < z.re ∧ z.re < 1 ∧ intervalSq 2 (star z) = Beta.sqUpper (star z) := by
    by_cases hk : k = 1
    · subst k
      have hstar : Tendsto star (𝓝 (C.cb : ℂ)) (𝓝 (C.cb : ℂ)) := by
        simpa only [Complex.star_def, Complex.conj_ofReal] using (continuous_star.tendsto (C.cb : ℂ))
      have hm : (-1 : ℝ) < (C.cb : ℂ).re := by simpa using C.order.2.1
      have hp : (C.cb : ℂ).re < (1 : ℝ) := by simpa using C.order.2.2.1.trans (by norm_num : (0 : ℝ) < 1)
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hm),
        Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hp),
        hstar.eventually (cb_root_germ C)] with z hzm hzp hroot _
      exact ⟨hzm,hzp,hroot⟩
    · exact Eventually.of_forall (fun _ h => False.elim (hk h))
  obtain ⟨s,hs,hsroot⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨q,hq,hqlens⟩ := endpoint_lens_neighborhood hD k
  let r := min B.radius (min s q)
  have hr : 0 < r := lt_min B.radius_pos (lt_min hs hq)
  have hrB : r ≤ B.radius := min_le_left _ _
  have hrs : r ≤ s := (min_le_right B.radius (min s q)).trans (min_le_left s q)
  have hrq : r ≤ q := (min_le_right B.radius (min s q)).trans (min_le_right s q)
  refine ⟨r,hr,hrB,?_⟩
  intro j t ht χ o z hz him
  have ht0 : t ≠ 0 := by intro ht0; simp [ht0] at ht
  have hzs := (B.shrink r hr hrB).phaseDisc.star_mem hz
  have hsi : 0 ≤ (star z).im := by simpa only [Complex.star_def,Complex.conj_im] using (neg_pos.mpr him).le
  have hh := B.lower_matching hP hD j ht0 χ o (ball_subset_ball hrB hz) him
    (hqlens z (ball_subset_ball hrq hz)).1 (hqlens (star z) (ball_subset_ball hrq hzs)).2
    (by
      intro hk
      obtain ⟨hm,hp,hroot⟩ := hsroot (ball_subset_ball hrs hz) hk
      exact ⟨hm,hp,hroot.trans (Beta.sqUpper_eq_sq hsi)⟩)
  simpa only [airyApproximation, not_le.mpr him, ite_false] using hh

#print axioms EndDisc.lower_matching_disc

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

