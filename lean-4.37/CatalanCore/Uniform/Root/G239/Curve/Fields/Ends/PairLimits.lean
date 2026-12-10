module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairCoefficient
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairAverage

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set

theorem shifted_sqrt_tendsto_zero (e : ℂ) :
    Tendsto (fun z : ℂ => Complex.sqrt (z - e)) (𝓝 e) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [sqrt_norm]
  have hcont : Continuous (fun z : ℂ => Real.sqrt ‖z - e‖) := by fun_prop
  have ht := hcont.tendsto e
  simpa only [sub_self, norm_zero, Real.sqrt_zero] using ht

theorem pairCoefficient_holo {f g : ℂ → ℂ} (e : ℝ) (b : Bool)
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ (pairCoefficient f g e b) {z : ℂ | 0 < z.im} := by
  have hs : DifferentiableOn ℂ (fun z : ℂ => Complex.sqrt (z - e)) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hd := (differentiableAt_id.sub_const (e : ℂ)).cpow_const
      (Or.inr (by simpa using hz.ne' : (z - (e : ℂ)).im ≠ 0)) (c := (2 : ℂ)⁻¹)
    exact hd.differentiableWithinAt
  have hn : ∀ z : ℂ, 0 < z.im → Complex.sqrt (z - e) ≠ 0 := by
    intro z hz
    apply sqrt_ne_zero
    intro he
    have hh := congrArg Complex.im (sub_eq_zero.mp he)
    simp only [Complex.ofReal_im] at hh
    linarith
  cases b
  · exact ((hf.sub hg).div_const 2).mul (hs.inv (fun z hz => hn z hz))
  · exact ((hf.sub hg).div_const 2).mul hs

theorem pairCoefficient_subpole_of_residues {f g : ℂ → ℂ} {e : ℝ} {a b : ℂ}
    (hf : Tendsto (fun z : ℂ => (z - e) * f z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 a))
    (hg : Tendsto (fun z : ℂ => (z - e) * g z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 b)) :
    Tendsto (fun z : ℂ => (z - e) * pairCoefficient f g e true z)
      (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 0) := by
  have ht := ((hf.sub hg).div_const 2).mul ((shifted_sqrt_tendsto_zero (e : ℂ)).mono_left nhdsWithin_le_nhds)
  simp only [mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by dsimp [pairCoefficient]; ring)

theorem pairAverage_residue {f g : ℂ → ℂ} {e : ℝ} {a : ℂ}
    (hf : Tendsto (fun z : ℂ => (z - e) * f z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 a))
    (hg : Tendsto (fun z : ℂ => (z - e) * g z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 a)) :
    Tendsto (fun z : ℂ => (z - e) * pairAverage f g z)
      (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 a) := by
  have ht := (hf.add hg).div_const 2
  have he : (a + a) / 2 = a := by ring
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by dsimp [pairAverage]; ring)

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
