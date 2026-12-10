module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Pair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.BoundaryOdd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoverValues
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux Band
 theorem HeightArc.start_eq_raw_of_negative_height (d : Data) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w ∈ CoverAux.upper,Complex.exp (Θ w)=d.phaseExp w)
    (hodd : ∀ w ∈ CoverAux.upper,Θ (deck w) = -Θ w) {j J : ℝ}
    (B : HeightArc d.ξ d.η (d.potential Θ) (j:ℂ)) (hlen : B.a<B.b)
    (hproj : d.realProjection j=J) (hheight : (rawPhase d (d.potential Θ) J).im<0) :
    j=-(rawLift d J)⁻¹ ∧ B.lift B.a=(rawLift d J:ℂ) := by
  have hj : j ≠ 0 := by
    intro hz
    have hh := (B.closed (left_mem_Icc.mpr B.le)).2
    rw [B.start,hz,Complex.ofReal_zero,deck,inv_zero,neg_zero] at hh
    exact hh rfl
  have hw := rawLift_pos d h.η_pos J
  have ht : ∀ r : ℝ,r ≠ 0 → Tendsto (d.potential Θ) (𝓝[CoverAux.upper] (r:ℂ))
      (𝓝 (boundaryTrace (d.potential Θ) r)) :=
    fun r hr => Integrals.potential_tendsto_boundary d h hu hΘ hexp hr
  have hb := boundary_odd_of_limits (d.potential_odd hΘ hodd) ht hw.ne'
  have hlevel := B.height B.a (left_mem_Icc.mpr B.le)
  have hcases := real_lift_cases d h.η_pos hj
  rw [hproj] at hcases
  have hbank : j=-(rawLift d J)⁻¹ := by
    rcases hcases with heq|heq
    · exfalso
      rw [B.start] at hlevel
      conv at hlevel => lhs; rw [heq]
      have hdeck : deck (rawLift d J:ℂ)=((-(rawLift d J)⁻¹:ℝ):ℂ) := by simp only [deck,Complex.ofReal_neg,Complex.ofReal_inv]
      rw [hdeck] at hlevel
      change boundaryTrace (d.potential Θ) (-(rawLift d J)⁻¹)=((B.a-B.b:ℝ):ℂ)*I at hlevel
      rw [hb] at hlevel
      have hi := congrArg Complex.im hlevel
      simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero] at hi
      change (boundaryTrace (d.potential Θ) (rawLift d J)).im<0 at hheight
      linarith
    · exact heq
  refine ⟨hbank,?_⟩
  rw [B.start,hbank]
  simp only [deck,Complex.ofReal_neg,Complex.ofReal_inv,inv_neg,inv_inv,neg_neg]
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)
 theorem boundary_value (hW : ContinuousOn W CoverAux.upper)
    (hc : ContinuousOn (continuedPotential W) finiteClosedUpper) :
    continuedPotential W (F.point:ℂ)=(F.bound:ℂ)*I := by
  have hmap : Tendsto (fun t => (A.map t).val) (𝓝[<] F.bound) (𝓝[finiteClosedUpper] (F.point:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨F.limit,Filter.Eventually.of_forall
      (fun t => ⟨(A.map t).property.1.le,upper_ne_zero (A.map t).property.1⟩)⟩
  have hl := ((hc _ ⟨by simp,Complex.ofReal_ne_zero.mpr F.point_ne_zero⟩).tendsto).comp hmap
  have he : (fun t => continuedPotential W (A.map t).val) =ᶠ[𝓝[<] F.bound]
      (fun t : ℝ => (t:ℂ)*I) := by
    have ht0 : ∀ᶠ t : ℝ in 𝓝[<] F.bound,0<t := nhdsWithin_le_nhds (Ioi_mem_nhds F.positive)
    filter_upwards [ht0,self_mem_nhdsWithin] with t ht0 htT
    rw [continuedPotential_eq hW (A.map t).property.1]
    exact A.level t (by rw [F.duration]; exact ⟨ht0,htT⟩)
  have hr : Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝[<] F.bound) (𝓝 ((F.bound:ℂ)*I)) :=
    (show Continuous (fun t : ℝ => (t:ℂ)*I) by fun_prop).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio F.bound))
  exact tendsto_nhds_unique hl (hr.congr' he.symm)
 theorem point_eq_deck_raw (d : Data) (h : d.Admissible) {J : ℝ}
    (hproj : d.realProjection F.point=J) (hW : ContinuousOn W CoverAux.upper)
    (hc : ContinuousOn (continuedPotential W) finiteClosedUpper)
    (hheight : (rawPhase d W J).im<0) : F.point=-(rawLift d J)⁻¹ := by
  rcases real_lift_cases d h.η_pos F.point_ne_zero with hh|hh
  · rw [hproj] at hh
    have hv := F.boundary_value hW hc
    rw [hh] at hv
    change boundaryTrace W (rawLift d J)=(F.bound:ℂ)*I at hv
    have hi := congrArg Complex.im hv
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero] at hi
    change (boundaryTrace W (rawLift d J)).im<0 at hheight
    linarith [F.positive]
  · simpa only [hproj] using hh
end FiniteEnd
#print axioms FiniteEnd.boundary_value
#print axioms FiniteEnd.point_eq_deck_raw
#print axioms HeightArc.start_eq_raw_of_negative_height
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc



