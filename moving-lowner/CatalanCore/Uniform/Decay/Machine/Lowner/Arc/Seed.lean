module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Roots
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Prefix

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- One cube direction gives a local inverse seed tending to the tip. -/
theorem seed_of_cubic_coordinate {W : ℂ → ℂ} {c ζ : ℂ}
    (hc : 0 < c.im) (hζ : ζ ^ 3 = Complex.I)
    (e : OpenPartialHomeomorph ℂ ℂ) (hsource : c ∈ e.source) (he0 : e c = 0)
    (hW : ∀ᶠ z in 𝓝 c, W z = (e z) ^ 3) :
    ∃ s : Seed W,
      Tendsto (fun t => (s.map t).val) (𝓝[Ioi 0] 0) (𝓝 c) ∧
      ∀ t ∈ Ioo 0 s.radius, e (s.map t).val = ζ * (cubeScale t : ℂ) := by
  classical
  let p : ℝ → ℂ := fun t => ζ * (cubeScale t : ℂ)
  have hp : Continuous p := by
    exact continuous_const.mul (Complex.continuous_ofReal.comp cubeScale_continuous)
  have hp0 : p 0 = 0 := by simp [p, cubeScale_zero]
  have htarget : (0 : ℂ) ∈ e.target := by simpa [he0] using e.map_source hsource
  have hinv0 : e.symm 0 = c := by simpa [he0] using e.left_inv hsource
  let f : ℝ → ℂ := fun t => e.symm (p t)
  have hf : ContinuousAt f 0 := by
    exact (e.continuousAt_symm htarget).comp_of_eq hp.continuousAt hp0
  have hf0 : f 0 = c := by simp [f, hp0, hinv0]
  have hft : Tendsto f (𝓝 0) (𝓝 c) := by simpa only [hf0] using hf.tendsto
  have hpt : ∀ᶠ t : ℝ in 𝓝 0, p t ∈ e.target :=
    hp.continuousAt.eventually (by simpa [hp0] using e.open_target.mem_nhds htarget)
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < (f t).im :=
    (Complex.continuous_im.tendsto c).comp hft |>.eventually (isOpen_Ioi.mem_nhds hc)
  have hval : ∀ᶠ t : ℝ in 𝓝 0, W (f t) = (e (f t)) ^ 3 := hft.eventually hW
  obtain ⟨a, b, hab, hsub⟩ := (hpt.and (hpos.and hval)).exists_Ioo_subset
  have hb : 0 < b := hab.2
  have hgood : ∀ t ∈ Ioo 0 b, f t ∈ PositiveLocus W := by
    intro t ht
    obtain ⟨htarget', him, hw⟩ := hsub ⟨hab.1.trans ht.1, ht.2⟩
    have he : e (f t) = p t := e.right_inv htarget'
    have hp3 : p t ^ 3 = (t : ℂ) * Complex.I := by
      simp only [p, mul_pow, hζ]
      have hh : (cubeScale t : ℂ) ^ 3 = (t : ℂ) := by
        exact_mod_cast cubeScale_cube ht.1.le
      rw [hh, mul_comm]
    rw [he, hp3] at hw
    exact ⟨him, by rw [hw]; simp, by rw [hw]; simpa using ht.1⟩
  have hmid : b / 2 ∈ Ioo 0 b := by constructor <;> linarith
  let d : Locus W := ⟨f (b / 2), hgood _ hmid⟩
  let g : ℝ → Locus W := fun t => if ht : t ∈ Ioo 0 b then ⟨f t, hgood t ht⟩ else d
  have hg : ∀ t ∈ Ioo 0 b, (g t).val = f t := by
    intro t ht
    simp only [g, dif_pos ht]
  have hgc : ContinuousOn g (Ioo 0 b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have heq : (fun u => (g u).val) =ᶠ[𝓝 t] f :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => hg u hu
    apply (continuousAt_congr heq).mpr
    exact (e.continuousAt_symm (hsub ⟨hab.1.trans ht.1, ht.2⟩).1).comp
      (f := p) hp.continuousAt
  have hgl : ∀ t ∈ Ioo 0 b, W (g t).val = (t : ℂ) * Complex.I := by
    intro t ht
    rw [hg t ht]
    obtain ⟨htarget', him, hw⟩ := hsub ⟨hab.1.trans ht.1, ht.2⟩
    rw [hw, show e (f t) = p t from e.right_inv htarget']
    simp only [p, mul_pow, hζ]
    have hh : (cubeScale t : ℂ) ^ 3 = (t : ℂ) := by
      exact_mod_cast cubeScale_cube ht.1.le
    rw [hh, mul_comm]
  refine ⟨⟨b, hb, g, hgc, hgl⟩, ?_, ?_⟩
  · have heq : (fun t => (g t).val) =ᶠ[𝓝[Ioi 0] 0] f := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hb)] with t ht0 htb
      exact hg t ⟨ht0, htb⟩
    exact (hft.mono_left nhdsWithin_le_nhds).congr' heq.symm
  · intro t ht
    change e (g t).val = p t
    rw [hg t ht]
    exact e.right_inv (hsub ⟨hab.1.trans ht.1, ht.2⟩).1

#print axioms seed_of_cubic_coordinate

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
