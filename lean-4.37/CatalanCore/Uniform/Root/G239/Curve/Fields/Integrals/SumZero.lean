module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.SumDifferential
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Extension

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem continuous_closedUpper_eq_const {f : ℂ → ℂ} {a : ℂ}
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im}) (ha : ∀ z : ℂ, 0 < z.im → f z=a) :
    ∀ z : ℂ, 0 ≤ z.im → f z=a := by
  intro z hz
  by_cases hp : 0 < z.im
  · exact ha z hp
  have him : z.im=0 := le_antisymm (not_lt.mp hp) hz
  have hzeq : z=(z.re : ℂ) := by apply Complex.ext <;> simp [him]
  rw [hzeq]
  haveI := upperReal_neBot z.re
  have ht : Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (z.re : ℂ)) (𝓝 (f (z.re : ℂ))) :=
    (hc (z.re : ℂ) (by simp)).mono (fun w hw => show 0 ≤ w.im from (show 0 < w.im from hw).le)
  have he : f =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (z.re : ℂ)] (fun _ => a) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ha w hw
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

 theorem sum_zero_primitives {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {g : Fin 4 → ℂ → ℂ} {l : Fin 4 → ℝ}
    (hc : ∀ k, ContinuousOn (g k) {z : ℂ | 0 ≤ z.im})
    (hd : ∀ k z, 0 < z.im → HasDerivAt (g k) (correctedSheet P y k z) z)
    (hi : ∀ k, Tendsto (fun z => g k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (l k : ℂ))) :
    ∃ g' : Fin 4 → ℂ → ℂ, ∃ l' : Fin 4 → ℝ,
      (∀ k, ContinuousOn (g' k) {z : ℂ | 0 ≤ z.im}) ∧
      (∀ k z, 0 < z.im → HasDerivAt (g' k) (correctedSheet P y k z) z) ∧
      (∀ k, Tendsto (fun z => g' k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (l' k : ℂ))) ∧
      ∀ z : ℂ, 0 ≤ z.im → ∑ k, g' k z=0 := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hsd (z : ℂ) (hz : 0 < z.im) : HasDerivAt (fun w => ∑ k, g k w) 0 z := by
    have ht := HasDerivAt.fun_sum (u := Finset.univ) (fun k hk => hd k z hz)
    rw [hy.sum_corrected h z hz] at ht
    exact ht
  obtain ⟨S,hS⟩ := ho.exists_is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (hsd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hsd z hz).deriv)
  have hlim := tendsto_finsetSum Finset.univ (fun k hk => hi k)
  have hf : (fun z => ∑ k, (g k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z))=(fun z => ∑ k, g k z) := by
    funext z; simp [Fin.sum_univ_succ] <;> ring
  rw [hf] at hlim
  have hval : (∑ k, (l k : ℂ))=((∑ k, l k : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
  rw [hval] at hlim
  have hle : (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) ≤
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
    inf_le_inf le_rfl (Filter.principal_mono.mpr (fun z hz => show 0 ≤ z.im from (show 0 < z.im from hz).le))
  have hconst : Tendsto (fun z => ∑ k, g k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 S) := by
    apply tendsto_const_nhds.congr'
    change ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}), S=∑ k, g k z
    rw [eventually_inf_principal]
    exact Filter.Eventually.of_forall (fun z hz => (hS z hz).symm)
  haveI := upperInfinity_neBot
  have hSval : S=((∑ k, l k : ℝ) : ℂ) := tendsto_nhds_unique hconst (hlim.mono_left hle)
  let c : ℝ := (∑ k, l k)/4
  let g' : Fin 4 → ℂ → ℂ := fun k z => g k z-(c : ℂ)
  let l' : Fin 4 → ℝ := fun k => l k-c
  have hc' (k : Fin 4) : ContinuousOn (g' k) {z : ℂ | 0 ≤ z.im} := (hc k).sub continuousOn_const
  have hsum (z : ℂ) (hz : 0 < z.im) : ∑ k, g' k z=0 := by
    have he : (∑ k, g' k z)=(∑ k, g k z)-((∑ k, l k : ℝ) : ℂ) := by
      dsimp [g']
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp [c]
      push_cast
      ring
    rw [he,hS z hz,hSval,sub_self]
  refine ⟨g',l',hc',?_,?_,?_⟩
  · intro k z hz
    exact (hd k z hz).sub_const (c : ℂ)
  · intro k
    have he : (fun z => g' k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)=
        (fun z => (g k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)-(c : ℂ)) := by
      funext z; dsimp [g']; ring
    rw [he]
    simpa only [l',Complex.ofReal_sub] using (hi k).sub_const (c : ℂ)
  · exact continuous_closedUpper_eq_const (continuousOn_finsetSum Finset.univ (fun k hk => hc' k)) hsum

#print axioms sum_zero_primitives
end CatalanCore.Uniform.Root.G239.Curve
