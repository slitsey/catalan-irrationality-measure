module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverTipSeparation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Sector
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcGeometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Machine.Lowner

theorem cover_tip_positive_contact (L : AnalyticLeg) {ξ η J T : ℝ} (hη : 0 < η) (hT : 0 < T)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (C : ClockedLift L ξ η W) (hv0 : C.v 0 = I) (hvd : deriv C.v 0 ≠ 0)
    {H : ℂ → ℂ} (hH : ContinuousAt H 0) (hH0 : 0<(H 0).re)
    (hclock : ∀ᶠ ζ in 𝓝 (0 : ℂ), W (C.v ζ) = ((T : ℂ)*I)*ζ^3*H ζ) :
    L.γ 0 ∈ closure (PositiveUpper (reflectedPotential L ξ η J W)) := by
  have h0W : (0 : ℂ) ∈ L.W := by simpa using L.Icc_subset 0 (by norm_num)
  have hva := C.v_hol.analyticOnNhd L.isOpen_W 0 h0W
  obtain ⟨δ,hδ,hoff⟩ := clock_quadrant_off_arc L hη.ne' C hv0 hvd
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hP : ContinuousAt (fun ζ => projection ξ η (C.v ζ)) 0 := by
    have hi : C.v 0 ∈ upper := by simp [hv0,upper]
    exact (differentiableAt_projection ξ η hi).continuousAt.comp (f := C.v) (x := 0) hva.continuousAt
  have hP0 : projection ξ η (C.v 0) = L.γ 0 := C.project 0 h0W
  have hp : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖projection ξ η (C.v ζ)-L.γ 0‖ < ε := by
    simpa only [mem_ball,dist_eq_norm,hP0] using hP.tendsto.eventually (ball_mem_nhds _ hε)
  have hvu : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.v ζ ∈ upper :=
    hva.continuousAt.preimage_mem_nhds (upper_open.mem_nhds (by simp [hv0,upper]))
  have hδev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ < δ := by
    have hh : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ ball (0 : ℂ) δ := ball_mem_nhds (0 : ℂ) hδ
    simpa only [mem_ball,dist_zero_right] using hh
  have hdomain : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ L.W := L.isOpen_W.mem_nhds h0W
  have hHr : ∀ᶠ ζ in 𝓝 (0:ℂ), 0<(H ζ).re :=
    (Complex.continuous_re.continuousAt.comp hH).tendsto.eventually (Ioi_mem_nhds hH0)
  obtain ⟨R,hR,hgood⟩ := Metric.mem_nhds_iff.mp (hdomain.and (hvu.and (hp.and (hδev.and (hclock.and hHr)))))
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      sectorParameter ρ t ∈ L.W ∧ C.v (sectorParameter ρ t) ∈ upper ∧
      ‖projection ξ η (C.v (sectorParameter ρ t))-L.γ 0‖ < ε ∧
      ‖sectorParameter ρ t‖ < δ ∧
      W (C.v (sectorParameter ρ t)) = ((T : ℂ)*I)*(sectorParameter ρ t)^3*H (sectorParameter ρ t) ∧
      0<(H (sectorParameter ρ t)).re := by
    apply hgood
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (sectorParameter_norm hρ.le ht) (by dsimp [ρ]; linarith)
  let v : ℝ → ℂ := fun t => C.v (sectorParameter ρ t)
  let z : ℝ → ℂ := fun t => projection ξ η (v t)
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) := C.v_hol.continuousOn.comp
    (sectorParameter_continuous ρ).continuousOn (fun t ht => (hpath t ht).1)
  have hzc : ContinuousOn z (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (differentiableAt_projection ξ η (hpath t ht).2.1).continuousAt.comp_continuousWithinAt (f := v) (x := t) (hvc t ht)
  have hvp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (v t).im := fun t ht => (hpath t ht).2.1
  have hzp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (z t).im := fun t ht => projection_mem_upper ξ hη (hvp t ht)
  have hRe (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0≤(sectorParameter ρ t).re := by
    have h1 : 0≤1-t := sub_nonneg.mpr ht.2
    have he : (sectorParameter ρ t).re=ρ*((1-t)*(Real.sqrt 3/2)) := by
      norm_num [sectorParameter,sectorDirection,sectorRoot,mul_re,mul_im]
      <;> ring
    rw [he]
    positivity
  have hzo : ∀ t ∈ Icc (0 : ℝ) 1, z t ∉ L.range := fun t ht =>
    hoff _ (hpath t ht).2.2.2.1 (hRe t ht) (sectorParameter_im hρ ht)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, W (v t) ≠ 0 := by
    intro t ht
    rw [show W (v t) = ((T : ℂ)*I)*(sectorParameter ρ t)^3*H (sectorParameter ρ t) from (hpath t ht).2.2.2.2.1]
    apply mul_ne_zero
    · apply mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne') I_ne_zero)
      apply pow_ne_zero
      intro he
      have hh := sectorParameter_im hρ ht
      simpa [he] using hh
    · intro he
      have hh := (hpath t ht).2.2.2.2.2
      rw [he,zero_re] at hh
      exact lt_irrefl _ hh
  have hneg : (W (v 0)).re < 0 := by
    rw [show W (v 0) = ((T : ℂ)*I)*(sectorParameter ρ 0)^3*H (sectorParameter ρ 0) from (hpath 0 (by norm_num)).2.2.2.2.1]
    have he : ((T:ℂ)*I)*(sectorParameter ρ 0)^3=(-(T*ρ^3):ℝ) := by
      rw [sectorParameter_zero,mul_pow,sectorRoot_cube]
      simp [mul_assoc,←Complex.ofReal_pow] <;> ring_nf <;> norm_num [I_sq,pow_succ]
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hT (pow_pos hρ 3))) (hpath 0 (by norm_num)).2.2.2.2.2
  have hpos : 0 < (W (v 1)).re := by
    rw [show W (v 1) = ((T : ℂ)*I)*(sectorParameter ρ 1)^3*H (sectorParameter ρ 1) from (hpath 1 (by norm_num)).2.2.2.2.1]
    have he : ((T:ℂ)*I)*(sectorParameter ρ 1)^3=(T*ρ^3:ℝ) := by
      rw [sectorParameter_one,mul_pow]
      norm_num [pow_succ,mul_assoc,←Complex.ofReal_pow] <;> ring_nf <;> norm_num [I_sq,pow_succ]
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos (mul_pos hT (pow_pos hρ 3)) (hpath 1 (by norm_num)).2.2.2.2.2
  have hpick := positive_endpoint_of_two_sheet_path L hη ha hJ hW hodd zero_le_one hzc hvc hzp hzo hvp (fun _ _ => rfl) hne hneg hpos
  rcases hpick with hpick | hpick
  · refine ⟨z 0,⟨hzp 0 (by norm_num),hpick⟩,?_⟩
    simpa only [dist_eq_norm,norm_sub_rev] using (hpath 0 (by norm_num)).2.2.1
  · refine ⟨z 1,⟨hzp 1 (by norm_num),hpick⟩,?_⟩
    simpa only [dist_eq_norm,norm_sub_rev] using (hpath 1 (by norm_num)).2.2.1

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.cover_tip_positive_contact


