module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockLeg
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.Compact
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.TipJet
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.TipLocal
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.Cubic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

 theorem ClockedLeg.clock_chord_bound {ξ η T : ℝ} {W : ℂ → ℂ} {endpoint : ℂ}
    (C : ClockedLeg ξ η W T endpoint) (hη : 0<η) (hT : 0<T) :
    ∃ K : ℝ, 0≤K ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      |T*s^3-T*t^3|≤K*‖C.leg.γ (s:ℂ)-C.leg.γ (t:ℂ)‖ := by
  let f : Icc (0:ℝ) 1 → ℂ := fun x => C.leg.γ (x.val:ℂ)
  let g : Icc (0:ℝ) 1 → ℝ := fun x => T*x.val^3
  have hf : Continuous f := by
    apply C.leg.continuousOn_γ.comp_continuous
    · exact Complex.continuous_ofReal.comp continuous_subtype_val
    · exact fun x => C.leg.Icc_subset x.val x.property
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (C.leg.injOn x.property y.property h)
  have hlocal : ∀ x : Icc (0:ℝ) 1, ∃ K : NNReal, ∃ U ∈ 𝓝 x,
      ∀ y ∈ U, ∀ z ∈ U, dist (g y) (g z)≤K*dist (f y) (f z) := by
    intro x
    by_cases hx : x.val=0
    · have hv : AnalyticAt ℂ C.clocked.v 0 := by
        exact C.clocked.v_hol.analyticAt (C.leg.isOpen_W.mem_nhds (C.leg.Icc_subset 0 (by norm_num)))
      have hgerm : (fun ζ => CoverAux.projection ξ η (C.clocked.v ζ)) =ᶠ[𝓝 (0:ℂ)] C.leg.γ := by
        filter_upwards [C.leg.isOpen_W.mem_nhds (C.leg.Icc_subset 0 (by norm_num))] with ζ hζ
        exact C.clocked.project ζ hζ
      obtain ⟨hga,hfirst,hsecond⟩ := projected_tip_jet hv C.lift_tip ξ η
      have hb : -(η:ℂ)*I*(deriv C.clocked.v 0)^2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hη.ne')) I_ne_zero)
          (pow_ne_zero _ C.lift_deriv_tip)
      have hγ := C.leg.analyticOnNhd _ (C.leg.Icc_subset 0 (by norm_num))
      have hz : deriv C.leg.γ 0=0 := hgerm.deriv_eq.symm.trans hfirst
      have hdd : HasDerivAt (deriv C.leg.γ) (-(η:ℂ)*I*(deriv C.clocked.v 0)^2) 0 :=
        hsecond.congr_of_eventuallyEq hgerm.deriv.symm
      obtain ⟨r,B,hr,hB,hchord⟩ := quadratic_chord_of_jet hγ hz hb hdd
      let K : NNReal := ⟨3*T*B,mul_nonneg (mul_nonneg (by norm_num) hT.le) hB⟩
      refine ⟨K,{y | y.val<r},?_,?_⟩
      · exact continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by rw [hx]; exact hr))
      · intro y hy z hz
        have hq := hchord y.val ⟨y.property.1,hy.le⟩ z.val ⟨z.property.1,hz.le⟩
        have hc := (clock_differences hT.le y.property z.property).2
        have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num : (0:ℝ)≤3) hT.le)
        simp only [f,g,Real.dist_eq,Complex.dist_eq]
        change |T*y.val^3-T*z.val^3|≤(3*T*B)*‖C.leg.γ (y.val:ℂ)-C.leg.γ (z.val:ℂ)‖
        nlinarith
    · have hγ := C.leg.analyticOnNhd _ (C.leg.Icc_subset x.val x.property)
      have hd : deriv C.leg.γ (x.val:ℂ) ≠ 0 := by
        by_cases he : x.val=1
        · have ht := C.tangent
          simp only [he,Complex.ofReal_one]
          intro hh
          rw [hh,Complex.zero_im] at ht
          exact lt_irrefl _ ht
        · exact C.leg.deriv_ne_zero x.val
            ⟨lt_of_le_of_ne x.property.1 (Ne.symm hx),lt_of_le_of_ne x.property.2 he⟩
      obtain ⟨B,V,hV,hchord⟩ := analytic_local_chord hγ hd
      let K : NNReal := ⟨3*T,mul_nonneg (by norm_num) hT.le⟩*B
      refine ⟨K,{y | (y.val:ℂ) ∈ V},?_,?_⟩
      · exact (Complex.continuous_ofReal.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hV
      · intro y hy z hz
        have hq := hchord (y.val:ℂ) hy (z.val:ℂ) hz
        have hc := (clock_differences hT.le y.property z.property).1
        have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num : (0:ℝ)≤3) hT.le)
        change dist (T*y.val^3) (T*z.val^3)≤((3*T)*B)*dist (C.leg.γ (y.val:ℂ)) (C.leg.γ (z.val:ℂ))
        rw [Real.dist_eq,Complex.dist_eq]
        have he : dist (y.val:ℂ) (z.val:ℂ)=|y.val-z.val| := by
          rw [Complex.dist_eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        rw [he,Complex.dist_eq] at hh
        nlinarith
  obtain ⟨K,hK⟩ := chord_bound_of_local hf hinj hlocal
  refine ⟨K,K.property,fun s hs t ht => ?_⟩
  have h := hK ⟨s,hs⟩ ⟨t,ht⟩
  simpa only [f,g,Real.dist_eq,Complex.dist_eq] using h

#print axioms ClockedLeg.clock_chord_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


