module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Lift
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric Bornology

/-- A positive vertical derivative gives a quadratic margin above a zero trace. -/
theorem eventually_sq_lt_of_pos_deriv {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hdpos : 0 < d) (h0 : f 0 = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ 2 < f t := by
  have hs := hd.tendsto_slope_zero_right
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), d / 2 < t⁻¹ • (f (0 + t) - f 0) :=
    hs.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [he, Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < d / 2)] with t ht htd
  have htpos : 0 < t := htd.1
  have hq : d / 2 < f t / t := by simpa [h0, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht
  have hh := (lt_div_iff₀ htpos).mp hq
  nlinarith [htd.2]

/-- A collar with prescribed real trace and a strict positive margin even on
its upper boundary. The quadratic margin allows the collar width to shrink
at the two endpoints. -/
theorem exists_positive_band_collar {F : ℂ → ℝ} (hF : Continuous F)
    {a b : ℝ} (hab : a < b) {V : Set ℂ} (hV : IsOpen V)
    (hKV : (Complex.ofReal '' Icc a b) ⊆ V)
    (hnear : ∀ x ∈ Ioo a b, ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → z.im ^ 2 < F z) :
    ∃ U : Set ℂ, IsOpen U ∧ IsBounded U ∧ U ⊆ {z | 0 < z.im} ∧
      closure U ⊆ V ∧ closure U ⊆ {z : ℂ | a ≤ z.re ∧ z.re ≤ b} ∧
      (∀ x : ℝ, (x : ℂ) ∈ closure U ↔ x ∈ Icc a b) ∧
      (∀ x ∈ Ioo a b, ∃ r > (0 : ℝ), ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ U) ∧
      ∀ z ∈ closure U, 0 < z.im → 0 < F z := by
  let K : Set ℂ := Complex.ofReal '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨W, hWo, hKW, hWV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨B, hBo, hKB, hBc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  let U : Set ℂ := W ∩ B ∩ {z : ℂ | a < z.re ∧ z.re < b} ∩
    {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im ^ 2 < F z}
  have hUo : IsOpen U := ((hWo.inter hBo).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))).inter
        (isOpen_lt continuous_const Complex.continuous_im) |>.inter
          (isOpen_lt (Complex.continuous_im.pow 2) hF)
  have hUW : U ⊆ W := fun _ hz => hz.1.1.1.1
  have hUB : U ⊆ B := fun _ hz => hz.1.1.1.2
  have hUre : U ⊆ {z : ℂ | a ≤ z.re ∧ z.re ≤ b} :=
    fun _ hz => ⟨hz.1.1.2.1.le, hz.1.1.2.2.le⟩
  have hclre : closure U ⊆ {z : ℂ | a ≤ z.re ∧ z.re ≤ b} :=
    closure_minimal hUre ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const))
  have hclF : closure U ⊆ {z : ℂ | z.im ^ 2 ≤ F z} :=
    closure_minimal (fun z hz => (show z.im ^ 2 < F z from hz.2).le)
      (isClosed_le (Complex.continuous_im.pow 2) hF)
  have htrace : ∀ x ∈ Ioo a b, (x : ℂ) ∈ closure U := by
    intro x hx
    let q : ℝ → ℂ := fun t => (x : ℂ) + (t : ℂ) * Complex.I
    have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
      have hqc : Continuous q := by dsimp [q]; fun_prop
      simpa [q] using (hqc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hxK : (x : ℂ) ∈ K := mem_image_of_mem Complex.ofReal ⟨hx.1.le, hx.2.le⟩
    have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), q t ∈ U := by
      filter_upwards [hq.eventually (hWo.mem_nhds (hKW hxK)),
        hq.eventually (hBo.mem_nhds (hKB hxK)), hq.eventually (hnear x hx), self_mem_nhdsWithin] with t htW htB htF htpos
      exact ⟨⟨⟨⟨htW, htB⟩, by simpa [q] using hx⟩, by simpa [q] using htpos⟩,
        htF (by simpa [q] using htpos)⟩
    exact mem_closure_of_tendsto hq he
  have hclosed : IsClosed {x : ℝ | (x : ℂ) ∈ closure U} :=
    isClosed_closure.preimage Complex.continuous_ofReal
  have hfull : Icc a b ⊆ {x : ℝ | (x : ℂ) ∈ closure U} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal htrace hclosed
  refine ⟨U, hUo, hBc.isBounded.subset (hUB.trans subset_closure),
    (fun _ hz => hz.1.2), (closure_mono hUW).trans hWV, hclre, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fun hx => by simpa using hclre hx, fun hx => hfull hx⟩
  · intro x hx
    have hxK : (x : ℂ) ∈ K := mem_image_of_mem Complex.ofReal ⟨hx.1.le, hx.2.le⟩
    have hre : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), a < z.re ∧ z.re < b :=
      (Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2))
    have he : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → z ∈ U := by
      filter_upwards [hWo.mem_nhds (hKW hxK), hBo.mem_nhds (hKB hxK), hre, hnear x hx] with z hzW hzB hzr hzF hzim
      exact ⟨⟨⟨⟨hzW, hzB⟩, hzr⟩, hzim⟩, hzF hzim⟩
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp he
    exact ⟨r, hr, fun z hz => hb hz.1 hz.2⟩
  · intro z hz hzpos
    exact lt_of_lt_of_le (sq_pos_of_pos hzpos) (hclF hz)

end CatalanCore.Uniform.Decay.Machine.RH



