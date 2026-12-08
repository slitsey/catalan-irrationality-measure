module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Clocked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.ClockBounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.SquareJet
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.Compact
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.TipJet
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.TipLocal

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology
open Lowner.Arc

 theorem ClockedLeg.clock_chord_bound {ξ η T : ℝ} {W : ℂ → ℂ} {endpoint : ℂ} {b : Bool}
    (C : ClockedLeg ξ η W T endpoint b) (hη : 0<η) (hT : 0<T) :
    ∃ K : ℝ, 0≤K ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      |clock b T s-clock b T t|≤K*‖C.leg.γ (s:ℂ)-C.leg.γ (t:ℂ)‖ := by
  let f : Icc (0:ℝ) 1 → ℂ := fun x => C.leg.γ (x.val:ℂ)
  let g : Icc (0:ℝ) 1 → ℝ := fun x => clock b T x.val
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
      let K : NNReal := ⟨15*T*B,mul_nonneg (mul_nonneg (by norm_num) hT.le) hB⟩
      refine ⟨K,{y | y.val<r},?_,?_⟩
      · exact continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by rw [hx]; exact hr))
      · intro y hy z hz
        have hq := hchord y.val ⟨y.property.1,hy.le⟩ z.val ⟨z.property.1,hz.le⟩
        have hc := (clock_differences b hT y.val y.property z.val z.property).2.1
        have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num : (0:ℝ)≤15) hT.le)
        simp only [f,g,Real.dist_eq,Complex.dist_eq]
        change |clock b T y.val-clock b T z.val|≤(15*T*B)*‖C.leg.γ (y.val:ℂ)-C.leg.γ (z.val:ℂ)‖
        nlinarith
    · by_cases he : x.val=1
      · obtain ⟨u,hua,hu0,hud,hgerm⟩ := C.end_coordinate
        let q : ℂ → ℂ := fun ζ => C.leg.γ (1-ζ)
        have hqa : AnalyticAt ℂ q 0 := by
          have hh : AnalyticAt ℂ C.leg.γ ((1:ℂ)-(0:ℂ)) := by
            simpa only [sub_zero,Complex.ofReal_one] using C.leg.analyticOnNhd _ (C.leg.Icc_subset 1 (by norm_num))
          exact AnalyticAt.comp (f := fun ζ : ℂ => (1:ℂ)-ζ) hh (by fun_prop)
        obtain ⟨_,hz,hdd⟩ := square_jet hua hu0 (C.leg.γ 1)
        have hzero : deriv q 0=0 := hgerm.deriv_eq.trans hz
        have hb : (2:ℂ)*(deriv u 0)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hud)
        have hsecond : HasDerivAt (deriv q) (2*(deriv u 0)^2) 0 :=
          hdd.congr_of_eventuallyEq hgerm.deriv
        obtain ⟨r,B,hr,hB,hchord⟩ := quadratic_chord_of_jet hqa hzero hb hsecond
        let K : NNReal := ⟨15*T*B,mul_nonneg (mul_nonneg (by norm_num) hT.le) hB⟩
        refine ⟨K,{y | 1-y.val<r},?_,?_⟩
        · exact (continuous_const.sub continuous_subtype_val).continuousAt.preimage_mem_nhds
            (isOpen_Iio.mem_nhds (by change 1-x.val<r; rw [he]; simpa only [sub_self] using hr))
        · intro y hy z hz
          have hq := hchord (1-y.val) ⟨by linarith [y.property.2],hy.le⟩
            (1-z.val) ⟨by linarith [z.property.2],hz.le⟩
          have hc := (clock_differences b hT y.val y.property z.val z.property).2.2
          have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num : (0:ℝ)≤150) hT.le)
          have hqe (s : ℝ) : q ((1-s:ℝ):ℂ)=C.leg.γ (s:ℂ) := by
            simp only [q,Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel]
          rw [hqe,hqe] at hh
          simp only [f,g,Real.dist_eq,Complex.dist_eq]
          change |clock b T y.val-clock b T z.val|≤(15*T*B)*‖C.leg.γ (y.val:ℂ)-C.leg.γ (z.val:ℂ)‖
          nlinarith [abs_nonneg ((1-y.val)^2-(1-z.val)^2),hT]
      · have hγ := C.leg.analyticOnNhd _ (C.leg.Icc_subset x.val x.property)
        have hd : deriv C.leg.γ (x.val:ℂ) ≠ 0 :=
          C.leg.deriv_ne_zero x.val
            ⟨lt_of_le_of_ne x.property.1 (Ne.symm hx),lt_of_le_of_ne x.property.2 he⟩
        obtain ⟨B,V,hV,hchord⟩ := analytic_local_chord hγ hd
        let K : NNReal := ⟨30*T,mul_nonneg (by norm_num) hT.le⟩*B
        refine ⟨K,{y | (y.val:ℂ) ∈ V},?_,?_⟩
        · exact (Complex.continuous_ofReal.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hV
        · intro y hy z hz
          have hq := hchord (y.val:ℂ) hy (z.val:ℂ) hz
          have hc := (clock_differences b hT y.val y.property z.val z.property).1
          have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num : (0:ℝ)≤30) hT.le)
          change dist (clock b T y.val) (clock b T z.val)≤((30*T)*B)*dist (C.leg.γ (y.val:ℂ)) (C.leg.γ (z.val:ℂ))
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
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc





