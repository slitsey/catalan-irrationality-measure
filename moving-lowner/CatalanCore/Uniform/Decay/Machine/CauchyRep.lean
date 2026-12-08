module

public import CatalanCore.Uniform.Decay.Machine.CauchyRepCore
public import CatalanCore.Uniform.Decay.Machine.ArcMorera
public import CatalanCore.Uniform.Decay.Machine.Plemelj
public import CatalanCore.Uniform.Decay.Machine.CauchyRepEnd
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# CR (cauchy-3), the Cauchy representation: glue, removability, identification

Curve-free.  Given a finite family of analytic legs (`AnalyticLeg`) and a finite set `Σ` of isolated
points (containing the leg ends), a function `G` holomorphic off `K = ⋃ range ∪ Σ` whose one-sided
continuations across each leg have the SAME jump as the Cauchy transform of the leg measures, and
whose ends are `o(1/(z-a))`, equals the Cauchy transform off `K` (Liouville).  See NOTES-pw.md
"Group F (cauchy-3)".
-/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology Metric Set Asymptotics

/-! ## Null sets -/

theorem volume_real_line_null : volume {z : ℂ | z.im = 0} = 0 := by
  have : {z : ℂ | z.im = 0} = ((LinearMap.ker Complex.imLm : Submodule ℝ ℂ) : Set ℂ) := by
    ext z; simp
  rw [this]
  refine Measure.addHaar_submodule volume _ (fun h => ?_)
  have : Complex.I ∈ (LinearMap.ker Complex.imLm : Submodule ℝ ℂ) := by rw [h]; trivial
  simp at this

theorem AnalyticLeg.volume_range (L : AnalyticLeg) : volume L.range = 0 := by
  have hS : volume (Complex.ofReal '' Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null (by rintro _ ⟨t, _, rfl⟩; simp) volume_real_line_null
  have hd : DifferentiableOn ℝ L.γ (Complex.ofReal '' Icc (0 : ℝ) 1) :=
    (L.differentiableOn.restrictScalars ℝ).mono (by rintro _ ⟨t, ht, rfl⟩; exact L.Icc_subset t ht)
  have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hS
  simpa [AnalyticLeg.range, Set.image_image] using this

/-! ## Gluing local holomorphic extensions -/

/-- Local holomorphic extensions across a null set `N` glue to one holomorphic function on `Ω`. -/
theorem glue_extension {Ω N : Set ℂ} (hN : volume N = 0) (hΩN : IsOpen (Ω \ N))
    {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (Ω \ N))
    (hloc : ∀ p ∈ Ω ∩ N, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ ∀ z ∈ U \ N, H z = E z) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧ ∀ z ∈ Ω \ N, F z = E z := by
  classical
  have hdense : Dense Nᶜ := by
    have : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ Nᶜ := by
      rw [ae_iff]; simpa using hN
    exact Measure.dense_of_ae this
  choose! U hUo hpU hUΩ H hHd hHE using hloc
  refine ⟨fun z => if z ∈ N then H z z else E z, ?_, ?_⟩
  · have key : ∀ p ∈ Ω ∩ N, ∀ w ∈ U p, (if w ∈ N then H w w else E w) = H p w := by
      intro p hp w hw
      by_cases hwN : w ∈ N
      · rw [if_pos hwN]
        have hwΩ : w ∈ Ω := hUΩ p hp hw
        have hw' : w ∈ Ω ∩ N := ⟨hwΩ, hwN⟩
        have hVo : IsOpen (U w ∩ U p) := (hUo w hw').inter (hUo p hp)
        have hwV : w ∈ U w ∩ U p := ⟨hpU w hw', hw⟩
        have heq : EqOn (H w) (H p) (U w ∩ U p) := by
          refine Set.EqOn.of_subset_closure (s := (U w ∩ U p) \ N) ?_
            ((hHd w hw').mono inter_subset_left).continuousOn
            ((hHd p hp).mono inter_subset_right).continuousOn diff_subset ?_
          · intro z hz
            rw [hHE w hw' z ⟨hz.1.1, hz.2⟩, hHE p hp z ⟨hz.1.2, hz.2⟩]
          · intro z hz
            have := hdense.open_subset_closure_inter hVo hz
            simpa [Set.diff_eq] using this
        exact heq hwV
      · rw [if_neg hwN]; exact (hHE p hp w ⟨hw, hwN⟩).symm
    intro p hp
    by_cases hpN : p ∈ N
    · have hp' : p ∈ Ω ∩ N := ⟨hp, hpN⟩
      have : DifferentiableOn ℂ (fun z => if z ∈ N then H z z else E z) (U p) :=
        (hHd p hp').congr (fun w hw => key p hp' w hw)
      exact (this.differentiableAt ((hUo p hp').mem_nhds (hpU p hp'))).differentiableWithinAt
    · have hpm : p ∈ Ω \ N := ⟨hp, hpN⟩
      have : DifferentiableAt ℂ E p := (hE p hpm).differentiableAt (hΩN.mem_nhds hpm)
      refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hΩN.mem_nhds hpm] with z hz
      simp [hz.2]
  · intro z hz; simp [hz.2]

/-! ## Isolated points: removability from `o(1/(z-a))` -/

/-- A function holomorphic off a finite set with `‖E z‖ ≤ ε/|z-a|` near each `a` (for every `ε`)
extends to an entire function. -/
theorem entire_of_finite_removable {S : Set ℂ} (hS : S.Finite) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E Sᶜ)
    (ho : ∀ a ∈ S, ∀ ε > 0, ∃ r > 0, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r → ‖E z‖ ≤ ε / ‖z - a‖) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ∉ S, F z = E z := by
  have hSc : IsClosed S := hS.isClosed
  have hopen : IsOpen ((univ : Set ℂ) \ S) := by
    simpa [Set.diff_eq] using hSc.isOpen_compl
  obtain ⟨F, hF, hFE⟩ := glue_extension (Ω := univ) (N := S) (hS.measure_zero volume) hopen
    (by simpa [Set.diff_eq] using hE) (by
    rintro a ⟨-, ha⟩
    obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp ((hS.diff (s := S) (t := {a})).isClosed.isOpen_compl) a
      (by simp [Set.diff_eq, ha])
    refine ⟨ball a r0, isOpen_ball, mem_ball_self hr0, subset_univ _, ?_⟩
    refine ⟨Function.update E a (limUnder (𝓝[≠] a) E), ?_, ?_⟩
    · refine Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds a hr0) ?_ ?_
      · intro z hz
        have hzS : z ∉ S := by
          intro hzS
          have hne : z ≠ a := fun h => hz.2 h
          exact (hball hz.1) ⟨hzS, hne⟩
        exact (show DifferentiableWithinAt ℂ E Sᶜ z from hE z hzS).mono (by
          intro w hw hwS
          exact hball hw.1 ⟨hwS, hw.2⟩)
      · rw [Asymptotics.isLittleO_iff]
        intro c hc
        obtain ⟨r1, hr1, h1⟩ := ho a ha (c / 2) (by positivity)
        set r2 := c / (2 * (‖E a‖ + 1)) with hr2
        have hr2p : 0 < r2 := by positivity
        have hev : ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ < min r1 r2 := by
          have : ∀ᶠ z in 𝓝 a, ‖z - a‖ < min r1 r2 := by
            have := ball_mem_nhds a (lt_min hr1 hr2p)
            filter_upwards [this] with z hz using by simpa [dist_eq_norm] using hz
          exact this.filter_mono nhdsWithin_le_nhds
        filter_upwards [hev, self_mem_nhdsWithin] with z hz hz0
        have hzpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz0)
        have h1' := h1 z hzpos (lt_of_lt_of_le hz (min_le_left _ _))
        have h2 : ‖E a‖ ≤ (c / 2) / ‖z - a‖ := by
          rw [le_div_iff₀ hzpos]
          have : ‖z - a‖ < r2 := lt_of_lt_of_le hz (min_le_right _ _)
          have h3 : ‖E a‖ * ‖z - a‖ ≤ ‖E a‖ * r2 :=
            mul_le_mul_of_nonneg_left this.le (norm_nonneg _)
          have h4 : ‖E a‖ * r2 ≤ c / 2 := by
            rw [hr2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [norm_nonneg (E a)]
          linarith
        have : ‖E z - E a‖ ≤ c / ‖z - a‖ := by
          calc ‖E z - E a‖ ≤ ‖E z‖ + ‖E a‖ := norm_sub_le _ _
            _ ≤ (c / 2) / ‖z - a‖ + (c / 2) / ‖z - a‖ := add_le_add h1' h2
            _ = c / ‖z - a‖ := by ring
        simpa [norm_inv, div_eq_mul_inv] using this
    · intro z hz
      have hne : z ≠ a := fun h => hz.2 (h ▸ ha)
      exact Function.update_of_ne hne _ _)
  exact ⟨F, differentiableOn_univ.mp hF, fun z hz => hFE z ⟨mem_univ _, hz⟩⟩


/-! ## Legs: holomorphy off the leg, one-sided data -/

theorem legTransform_differentiableAt (L : AnalyticLeg) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h L.W)
    {z : ℂ} (hz : z ∉ L.range) : DifferentiableAt ℂ (legTransform L h) z := by
  have hc : ContinuousOn (fun t : ℝ => L.γ (t : ℂ)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have hg : ContinuousOn (fun t : ℝ => h (t : ℂ)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hh.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have := differentiableAt_param hg hc (z₀ := z) (fun t ht h0 => hz ⟨t, by rwa [uIcc_of_le zero_le_one] at ht, h0⟩)
  exact this

theorem image_open_of_deriv {L : AnalyticLeg} {V : Set ℂ} (hV : IsOpen V) (hVW : V ⊆ L.W)
    (hd : ∀ τ ∈ V, deriv L.γ τ ≠ 0) : IsOpen (L.γ '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨τ, hτ, rfl⟩
  have hs : HasStrictDerivAt L.γ (deriv L.γ τ) τ := (L.analyticOnNhd τ (hVW hτ)).hasStrictDerivAt
  rw [← hs.map_nhds_eq (hd τ hτ)]
  exact image_mem_map (hV.mem_nhds hτ)

/-- One-sided holomorphic continuations of `G` across the leg near `t₀`, with the Plemelj jump. -/
def GJump (L : AnalyticLeg) (h : ℂ → ℂ) (G : ℂ → ℂ) (t₀ : ℝ) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ (t₀ : ℂ) ∈ V ∧ V ⊆ L.W ∧ (∀ τ ∈ V, deriv L.γ τ ≠ 0) ∧
    ∃ Gp Gm : ℂ → ℂ, DifferentiableOn ℂ Gp (L.γ '' V) ∧ DifferentiableOn ℂ Gm (L.γ '' V) ∧
      (∀ τ ∈ V, 0 < τ.im → G (L.γ τ) = Gp (L.γ τ)) ∧ (∀ τ ∈ V, τ.im < 0 → G (L.γ τ) = Gm (L.γ τ)) ∧
      ∀ τ ∈ V, Gp (L.γ τ) - Gm (L.γ τ) = -(2 * Real.pi * Complex.I) * (h τ / deriv L.γ τ)

/-- The leg system: legs with densities, and the finite set `Σ` of isolated points (ends included). -/
structure LegSystem (ι : Type) [Fintype ι] where
  L : ι → AnalyticLeg
  h : ι → ℂ → ℂ
  hh : ∀ i, DifferentiableOn ℂ (h i) (L i).W
  Sg : Set ℂ
  Sg_finite : Sg.Finite
  ends : ∀ i, (L i).γ ((0 : ℝ) : ℂ) ∈ Sg ∧ (L i).γ ((1 : ℝ) : ℂ) ∈ Sg
  arc_Sg : ∀ i, Disjoint (L i).arc Sg
  arc_disj : ∀ i j, i ≠ j → Disjoint (L i).arc (L j).range

namespace LegSystem
variable {ι : Type} [Fintype ι] (S : LegSystem ι)

/-- The support: all legs and the isolated points. -/
def supp : Set ℂ := (⋃ i, (S.L i).range) ∪ S.Sg

/-- The sum of the leg transforms. -/
noncomputable def T (z : ℂ) : ℂ := ∑ i, legTransform (S.L i) (S.h i) z

theorem isClosed_supp : IsClosed S.supp :=
  (isClosed_iUnion_of_finite fun i => (S.L i).isCompact_range.isClosed).union S.Sg_finite.isClosed

theorem isCompact_supp : IsCompact S.supp :=
  (isCompact_iUnion fun i => (S.L i).isCompact_range).union S.Sg_finite.isCompact

theorem T_differentiableAt {z : ℂ} (hz : z ∉ S.supp) : DifferentiableAt ℂ S.T z := by
  have : DifferentiableAt ℂ (fun z => ∑ i, legTransform (S.L i) (S.h i) z) z :=
    DifferentiableAt.fun_sum fun i _ => legTransform_differentiableAt (S.L i) (S.hh i)
      (fun hr => hz (Or.inl (mem_iUnion.2 ⟨i, hr⟩)))
  exact this

theorem Sg_subset : S.Sg ⊆ S.supp := fun _ h => Or.inr h

theorem diff_eq : S.Sgᶜ \ (S.supp \ S.Sg) = S.suppᶜ := by
  ext z
  simp only [mem_diff, mem_compl_iff]
  constructor
  · rintro ⟨h1, h2⟩ h3; exact h2 ⟨h3, h1⟩
  · intro h; exact ⟨fun hs => h (S.Sg_subset hs), fun hh => h hh.1⟩

theorem volume_N : volume (S.supp \ S.Sg) = 0 := by
  refine measure_mono_null ?_ (measure_iUnion_null fun i => (S.L i).volume_range)
  intro z hz
  rcases hz.1 with h | h
  · exact h
  · exact absurd h hz.2

/-- Every point of `supp \ Σ` lies on an open arc. -/
theorem mem_arc_of_mem {p : ℂ} (hp : p ∈ S.supp \ S.Sg) : ∃ i, p ∈ (S.L i).arc := by
  rcases hp.1 with h | h
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 h
    refine ⟨i, s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩
    · rintro rfl; exact hp.2 (S.ends i).1
    · rintro rfl; exact hp.2 (S.ends i).2
  · exact absurd h hp.2

end LegSystem

theorem LegSystem.volume_supp {ι : Type} [Fintype ι] (S : LegSystem ι) : volume S.supp = 0 := by
  have h1 : S.supp ⊆ (S.supp \ S.Sg) ∪ S.Sg := fun z hz => by
    by_cases h : z ∈ S.Sg
    · exact Or.inr h
    · exact Or.inl ⟨hz, h⟩
  exact measure_mono_null h1 (measure_union_null S.volume_N (S.Sg_finite.measure_zero volume))

/-- The end condition on the physical branch `G` (curve side): a growth bound `|G z| ≤ C |z-a|^(-β)` with
`β < 1` near the isolated point `a` (for an algebraic branch, the Cauchy root bound from the local orders
of the coefficients at `a`). Nothing about the leg densities is assumed at the ends. -/
def EndGrowth {ι : Type} [Fintype ι] (S : LegSystem ι) (G : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ C β r : ℝ, 0 ≤ C ∧ β < 1 ∧ 0 < r ∧
    ∀ z, z ∉ S.supp → 0 < ‖z - a‖ → ‖z - a‖ < r → ‖G z‖ ≤ C * ‖z - a‖ ^ (-β)

theorem LegSystem.pointwise_F1 {ι : Type} [Fintype ι] (S : LegSystem ι) {G F₁ : ℂ → ℂ}
    (hF₁ : ∀ z, z ∉ S.supp → F₁ z = G z - S.T z) {z : ℂ} (hz : z ∉ S.supp) {B : ℝ}
    (hG : ‖G z‖ ≤ B) :
    ENNReal.ofReal ‖F₁ z‖ ≤ ENNReal.ofReal B + ∑ i, legU (S.L i) (S.h i) z := by
  rw [hF₁ z hz]
  have hT : ‖S.T z‖ ≤ ∑ i, ‖legTransform (S.L i) (S.h i) z‖ := by
    unfold LegSystem.T
    exact norm_sum_le _ _
  calc ENNReal.ofReal ‖G z - S.T z‖
      ≤ ENNReal.ofReal (‖G z‖ + ∑ i, ‖legTransform (S.L i) (S.h i) z‖) :=
        ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add le_rfl hT))
    _ = ENNReal.ofReal ‖G z‖ + ∑ i, ENNReal.ofReal ‖legTransform (S.L i) (S.h i) z‖ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
    _ ≤ ENNReal.ofReal B + ∑ i, legU (S.L i) (S.h i) z :=
        add_le_add (ENNReal.ofReal_le_ofReal hG)
          (Finset.sum_le_sum fun i _ => ofReal_norm_legTransform_le _ _ _)

theorem LegSystem.area_small_of_growth {ι : Type} [Fintype ι] (S : LegSystem ι) {G F₁ : ℂ → ℂ}
    (hF₁ : ∀ z, z ∉ S.supp → F₁ z = G z - S.T z) {a : ℂ} (ha : a ∈ S.supp)
    {C β r : ℝ} (hC : 0 ≤ C) (hβ : β < 1) (hr : 0 < r)
    (hG : ∀ z, z ∉ S.supp → 0 < ‖z - a‖ → ‖z - a‖ < r → ‖G z‖ ≤ C * ‖z - a‖ ^ (-β)) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ * ∫⁻ z in ball a δ, ENNReal.ofReal ‖F₁ z‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ *
      ((∫⁻ z in ball a δ, ENNReal.ofReal (C * ‖z - a‖ ^ (-β))) +
        ∑ i, ∫⁻ z in ball a δ, legU (S.L i) (S.h i) z)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [mul_add, Finset.mul_sum]
    have h0 := tendsto_area_rpow hC hβ a
    have h1 : Tendsto (fun δ : ℝ => ∑ i, ENNReal.ofReal δ⁻¹ * ∫⁻ z in ball a δ, legU (S.L i) (S.h i) z)
        (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset ι) (f := fun i δ => ENNReal.ofReal δ⁻¹ *
        ∫⁻ z in ball a δ, legU (S.L i) (S.h i) z) (a := fun _ => 0)
        (fun i _ => legU_area_small (S.L i) (S.hh i) a)
      simpa using this
    simpa using h0.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun δ => zero_le') ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  refine mul_le_mul' le_rfl ?_
  have hae : ∀ᵐ z ∂(volume.restrict (ball a δ)), ENNReal.ofReal ‖F₁ z‖ ≤
      ENNReal.ofReal (C * ‖z - a‖ ^ (-β)) + ∑ i, legU (S.L i) (S.h i) z := by
    have h1 : ∀ᵐ z ∂(volume.restrict (ball a δ)), z ∉ S.supp :=
      ae_restrict_of_ae (by
        rw [ae_iff]; simpa using S.volume_supp)
    filter_upwards [h1, ae_restrict_mem measurableSet_ball] with z hz hzb
    have hza : z ≠ a := fun h => hz (h ▸ ha)
    have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    have hlt : ‖z - a‖ < δ := by simpa [dist_eq_norm] using hzb
    exact S.pointwise_F1 hF₁ hz (hG z hz hpos (lt_trans hlt hδ.2))
  calc ∫⁻ z in ball a δ, ENNReal.ofReal ‖F₁ z‖
      ≤ ∫⁻ z in ball a δ, (ENNReal.ofReal (C * ‖z - a‖ ^ (-β)) + ∑ i, legU (S.L i) (S.h i) z) :=
        lintegral_mono_ae hae
    _ = (∫⁻ z in ball a δ, ENNReal.ofReal (C * ‖z - a‖ ^ (-β))) +
        ∫⁻ z in ball a δ, ∑ i, legU (S.L i) (S.h i) z :=
        lintegral_add_left (by fun_prop) _
    _ = _ := by
        rw [lintegral_finsetSum']
        intro i _
        exact (aemeasurable_legU (S.L i) (S.hh i)).mono_measure Measure.restrict_le_self

/-- **Extension theorem.** `G − T` extends to an entire function when: `G` is holomorphic off the
support, its one-sided continuations across every leg have the Plemelj jump of the leg transform, and
`G − T` is `o(1/|z-a|)` at the isolated points. -/
theorem LegSystem.exists_entire {ι : Type} [Fintype ι] (S : LegSystem ι) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G S.suppᶜ)
    (hJ : ∀ i (t₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) 1 → GJump (S.L i) (S.h i) G t₀)
    (hend : ∀ a ∈ S.Sg, EndGrowth S G a) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ∉ S.supp, F z = G z - S.T z := by
  classical
  have hNnull := S.volume_N
  have hopen : IsOpen (S.Sgᶜ \ (S.supp \ S.Sg)) := by
    have : S.Sgᶜ \ (S.supp \ S.Sg) = S.suppᶜ := S.diff_eq
    rw [this]; exact S.isClosed_supp.isOpen_compl
  have hEd : DifferentiableOn ℂ (fun z => G z - S.T z) (S.Sgᶜ \ (S.supp \ S.Sg)) := by
    have : S.Sgᶜ \ (S.supp \ S.Sg) = S.suppᶜ := S.diff_eq
    rw [this]
    intro z hz
    exact (((hG z hz).differentiableAt (S.isClosed_supp.isOpen_compl.mem_nhds hz)).sub
      (S.T_differentiableAt hz)).differentiableWithinAt
  obtain ⟨F₁, hF₁d, hF₁E⟩ := glue_extension (Ω := S.Sgᶜ) (N := S.supp \ S.Sg) hNnull hopen hEd (by
    rintro p ⟨hpΩ, hpN⟩
    obtain ⟨i, hpi⟩ := S.mem_arc_of_mem hpN
    obtain ⟨t₀, ht₀, rfl⟩ := hpi
    obtain ⟨V, Tp, Tm, hVo, ht0V, hVW, hinj, hder, -, hTp, hTm, hTpc, hTmc, hTj, harc⟩ :=
      plemelj (S.L i) (S.hh i) ht₀
    obtain ⟨V2, hV2o, ht0V2, hV2W, hder2, Gp, Gm, hGp, hGm, hGpc, hGmc, hGj⟩ := hJ i t₀ ht₀
    set V' := V ∩ V2 with hV'
    have hV'o : IsOpen V' := hVo.inter hV2o
    have hV'W : V' ⊆ (S.L i).W := fun τ hτ => hVW hτ.1
    have hUo : IsOpen ((S.L i).γ '' V') :=
      image_open_of_deriv hV'o hV'W (fun τ hτ => hder τ hτ.1)
    -- the other legs
    set O : Set ℂ := (⋃ j ∈ ({i}ᶜ : Set ι), (S.L j).range)ᶜ ∩ S.Sgᶜ with hO
    have hOo : IsOpen O := by
      exact ((Set.toFinite _).isClosed_biUnion
        fun j _ => (S.L j).isCompact_range.isClosed).isOpen_compl.inter
          S.Sg_finite.isClosed.isOpen_compl
    have hpO : (S.L i).γ (t₀ : ℂ) ∈ O := by
      refine ⟨?_, fun h => ?_⟩
      · intro hmem
        obtain ⟨j, hj, hjr⟩ := mem_iUnion₂.1 hmem
        exact Set.disjoint_left.1 (S.arc_disj i j (fun h => hj h.symm)) ⟨t₀, ht₀, rfl⟩ hjr
      · exact Set.disjoint_left.1 (S.arc_Sg i) ⟨t₀, ht₀, rfl⟩ h
    set R : ℂ → ℂ := fun z => ∑ j ∈ Finset.univ.erase i, legTransform (S.L j) (S.h j) z with hR
    have hRd : DifferentiableOn ℂ R O := by
      intro z hz
      have : DifferentiableAt ℂ R z := by
        refine DifferentiableAt.fun_sum fun j hj => legTransform_differentiableAt (S.L j) (S.hh j) ?_
        intro hr
        exact hz.1 (mem_iUnion₂.2 ⟨j, (Finset.mem_erase.1 hj).1, hr⟩)
      exact this.differentiableWithinAt
    have hTsplit : ∀ z, S.T z = legTransform (S.L i) (S.h i) z + R z := fun z => by
      unfold LegSystem.T
      rw [hR]; simp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine ⟨(S.L i).γ '' V' ∩ O, hUo.inter hOo, ⟨⟨t₀, ⟨ht0V, ht0V2⟩, rfl⟩, hpO⟩, ?_, ?_⟩
    · exact fun z hz => hz.2.2
    · refine ⟨fun z => Gp z - Tp z - R z, ?_, ?_⟩
      · intro z hz
        obtain ⟨⟨τ, hτ, rfl⟩, hzO⟩ := hz
        have hs1 : (S.L i).γ '' V' ∩ O ⊆ (S.L i).γ '' V := fun w hw => image_mono inter_subset_left hw.1
        have hs2 : (S.L i).γ '' V' ∩ O ⊆ (S.L i).γ '' V2 := fun w hw => image_mono inter_subset_right hw.1
        have hs3 : (S.L i).γ '' V' ∩ O ⊆ O := fun w hw => hw.2
        exact (((hGp.mono hs2).sub (hTp.mono hs1)).sub (hRd.mono hs3)) _ ⟨⟨τ, hτ, rfl⟩, hzO⟩
      · rintro z ⟨⟨⟨τ, hτ, rfl⟩, hzO⟩, hzN⟩
        have hτim : τ.im ≠ 0 := by
          intro h0
          have : (S.L i).γ τ ∈ (S.L i).arc := (harc τ hτ.1).2 h0
          exact hzN ⟨Or.inl (mem_iUnion.2 ⟨i, (S.L i).arc_subset_range this⟩),
            fun hs => Set.disjoint_left.1 (S.arc_Sg i) this hs⟩
        have hjump := hGj τ hτ.2
        have hjump2 := hTj τ hτ.1
        have hEz : G ((S.L i).γ τ) - S.T ((S.L i).γ τ) =
            G ((S.L i).γ τ) - legTransform (S.L i) (S.h i) ((S.L i).γ τ) - R ((S.L i).γ τ) := by
          rw [hTsplit]; ring
        show Gp _ - Tp _ - R _ = _
        rw [hEz]
        rcases lt_or_gt_of_ne hτim with hneg | hpos
        · rw [hGmc τ hτ.2 hneg, hTmc τ hτ.1 hneg]
          have : Gp ((S.L i).γ τ) - Gm ((S.L i).γ τ) = Tp ((S.L i).γ τ) - Tm ((S.L i).γ τ) := by
            rw [hjump, hjump2]
          linear_combination this
        · rw [hGpc τ hτ.2 hpos, hTpc τ hτ.1 hpos])
  -- the isolated points
  have hF₁d' : DifferentiableOn ℂ F₁ S.Sgᶜ := hF₁d
  obtain ⟨F, hFd, hFE⟩ := entire_of_finite_removable S.Sg_finite hF₁d' (by
    intro a ha ε hε
    obtain ⟨C, β, r, hC, hβ, hr, hG⟩ := hend a ha
    obtain ⟨r1, hr1, hball⟩ := Metric.isOpen_iff.mp
      ((S.Sg_finite.diff (s := S.Sg) (t := {a})).isClosed.isOpen_compl) a (by simp [Set.diff_eq, ha])
    have hsmall := S.area_small_of_growth (F₁ := F₁) (G := G)
      (fun z hz => hF₁E z ⟨fun h => hz (Or.inr h), fun h => hz h.1⟩) (S.Sg_subset ha) hC hβ hr hG
    have hdiff : DifferentiableOn ℂ F₁ (ball a r1 \ {a}) := hF₁d'.mono (fun z hz hzS =>
      hball hz.1 ⟨hzS, hz.2⟩)
    exact littleO_of_area_small hr1 hdiff hsmall ε hε)
  refine ⟨F, hFd, fun z hz => ?_⟩
  have hzSg : z ∉ S.Sg := fun h => hz (Or.inr h)
  rw [hFE z hzSg]
  exact hF₁E z ⟨hzSg, fun h => hz h.1⟩


/-! ## Identification with the Cauchy transform -/

/-- **Cauchy representation (items (i)-(iii))**: `G` equals the Cauchy transform of `μ` off the
support, when `μ` has transform `T` (the sum of the leg transforms) off the support, `μ` is carried by
the support, and `G` decays at infinity. -/
theorem LegSystem.eq_cauchyTransform {ι : Type} [Fintype ι] (S : LegSystem ι) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G S.suppᶜ)
    (hJ : ∀ i (t₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) 1 → GJump (S.L i) (S.h i) G t₀)
    (hend : ∀ a ∈ S.Sg, EndGrowth S G a)
    (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ} (hμR : ∀ᵐ s ∂μ, ‖s‖ ≤ R)
    (hμT : ∀ z ∉ S.supp, cauchyTransform μ z = S.T z)
    (hG0 : Tendsto G (cocompact ℂ) (𝓝 0)) {z : ℂ} (hz : z ∉ S.supp) :
    G z = cauchyTransform μ z := by
  obtain ⟨F, hF, hFE⟩ := S.exists_entire hG hJ hend
  refine eq_cauchyTransform_of_ext S.isCompact_supp μ hμR hG0 hF (fun w hw => ?_) hz
  rw [hFE w hw, hμT w hw]

/-! ## The mass: the residue at infinity -/

/-- `z · C[μ](z) → μ(ℂ)` at infinity, for a finite measure carried by a ball. -/
theorem tendsto_mul_cauchyTransform (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ}
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) :
    Tendsto (fun z => z * cauchyTransform μ z) (cocompact ℂ) (𝓝 ((μ.real univ : ℝ) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun z : ℂ => (2 * R / ‖z‖) * μ.real univ) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun z : ℂ => 2 * R / ‖z‖) (cocompact ℂ) (𝓝 0) :=
      (tendsto_const_nhds (x := 2 * R)).div_atTop h1
    simpa using h2.mul_const (μ.real univ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ z : ℂ in cocompact ℂ, max (2 * R) 1 ≤ ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with z hz
  have hz2 : 2 * R ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le one_pos hz1
  have hfar : ∀ᵐ s ∂μ, ‖z‖ / 2 ≤ ‖z - s‖ := by
    filter_upwards [hμ] with s hs
    have : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := by
      calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hmeas : Measurable fun s : ℂ => (z - s)⁻¹ := (measurable_const.sub measurable_id).inv
  have hint : Integrable (fun s : ℂ => z * (z - s)⁻¹) μ := by
    refine Integrable.of_bound (C := 2) (hmeas.const_mul z).aestronglyMeasurable ?_
    filter_upwards [hfar] with s hs
    rw [norm_mul, norm_inv]
    have hzs : 0 < ‖z - s‖ := lt_of_lt_of_le (by positivity) hs
    rw [← div_eq_mul_inv, div_le_iff₀ hzs]
    linarith
  have hid : z * cauchyTransform μ z - ((μ.real univ : ℝ) : ℂ) = ∫ s, (z * (z - s)⁻¹ - 1) ∂μ := by
    rw [integral_sub hint (integrable_const _), integral_const, cauchyTransform, integral_const_mul]
    simp
  rw [hid]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hfar, hμ] with s hs hsR
  have hzs : 0 < ‖z - s‖ := lt_of_lt_of_le (by positivity) hs
  have hne : z - s ≠ 0 := norm_pos_iff.mp hzs
  have : z * (z - s)⁻¹ - 1 = s * (z - s)⁻¹ := by field_simp; ring
  rw [this, norm_mul, norm_inv]
  have h1 : ‖s‖ * ‖z - s‖⁻¹ ≤ R * (‖z‖ / 2)⁻¹ := by
    have h0 : 0 ≤ ‖s‖ := norm_nonneg _
    have : ‖z - s‖⁻¹ ≤ (‖z‖ / 2)⁻¹ := inv_anti₀ (by positivity) hs
    calc ‖s‖ * ‖z - s‖⁻¹ ≤ ‖s‖ * (‖z‖ / 2)⁻¹ := mul_le_mul_of_nonneg_left this h0
      _ ≤ R * (‖z‖ / 2)⁻¹ := mul_le_mul_of_nonneg_right hsR (by positivity)
  calc ‖s‖ * ‖z - s‖⁻¹ ≤ R * (‖z‖ / 2)⁻¹ := h1
    _ = 2 * R / ‖z‖ := by rw [inv_div]; ring

/-- **The mass (item (iv))**: if `G = C[μ]` and `z G(z) → m` at infinity (the form of T3b
`inf_eval_proved`: the end chart at `∞` gives `G ~ m / z`), then `μ(ℂ) = m`. -/
theorem mass_eq_of_residue (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ} (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R)
    {G : ℂ → ℂ} {m : ℂ} (hGC : ∀ᶠ z in cocompact ℂ, G z = cauchyTransform μ z)
    (hinf : Tendsto (fun z => z * G z) (cocompact ℂ) (𝓝 m)) : ((μ.real univ : ℝ) : ℂ) = m := by
  have h1 := tendsto_mul_cauchyTransform μ hμ
  have h2 : Tendsto (fun z => z * G z) (cocompact ℂ) (𝓝 ((μ.real univ : ℝ) : ℂ)) :=
    h1.congr' (by filter_upwards [hGC] with z hz; rw [hz])
  exact tendsto_nhds_unique h2 hinf


/-! ## The leg measure and its Cauchy transform -/

/-- The measure `h(t) dt` (real density) on `[0,1]`, pushed forward by the leg: the form of
`pieceMeasure` on a band whose density has constant sign (`ρ = ± Im(F' γ')/π`, real analytic). -/
noncomputable def legMeasure (L : AnalyticLeg) (h : ℂ → ℂ) : Measure ℂ :=
  Measure.map (fun t : ℝ => L.γ (t : ℂ))
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity fun t => ENNReal.ofReal (h (t : ℂ)).re)

/-- The density is real and nonnegative on the leg. -/
def RealDensity (h : ℂ → ℂ) : Prop := ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (h (t : ℂ)).im = 0 ∧ 0 ≤ (h (t : ℂ)).re

section LegMeasure
variable (L : AnalyticLeg) {h : ℂ → ℂ}

theorem legMeasure_aemeasurable (hh : DifferentiableOn ℂ h L.W) :
    AEMeasurable (fun t : ℝ => L.γ (t : ℂ))
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity fun t => ENNReal.ofReal (h (t : ℂ)).re) := by
  have hc : ContinuousOn (fun t : ℝ => L.γ (t : ℂ)) (Icc (0 : ℝ) 1) :=
    L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  exact (hc.aemeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)

theorem legMeasure_finite (hh : DifferentiableOn ℂ h L.W) : IsFiniteMeasure (legMeasure L h) := by
  have hc : ContinuousOn (fun t : ℝ => (h (t : ℂ)).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hh.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht))
  have hi : IntegrableOn (fun t : ℝ => (h (t : ℂ)).re) (Icc (0 : ℝ) 1) :=
    hc.integrableOn_compact isCompact_Icc
  haveI : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) 1)).withDensity fun t =>
      ENNReal.ofReal (h (t : ℂ)).re) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  unfold legMeasure
  infer_instance

theorem legMeasure_ae_mem_range (hh : DifferentiableOn ℂ h L.W) :
    ∀ᵐ s ∂legMeasure L h, s ∈ L.range := by
  unfold legMeasure
  refine (ae_map_iff (legMeasure_aemeasurable L hh) L.isCompact_range.isClosed.measurableSet).2 ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨t, ht, rfl⟩

theorem cauchyTransform_legMeasure (hh : DifferentiableOn ℂ h L.W) (hr : RealDensity h) {z : ℂ} :
    cauchyTransform (legMeasure L h) z = legTransform L h z := by
  unfold cauchyTransform legMeasure legTransform kern
  have hmeas : Measurable fun s : ℂ => (z - s)⁻¹ := (measurable_const.sub measurable_id).inv
  rw [integral_map (legMeasure_aemeasurable L hh) hmeas.aestronglyMeasurable]
  have hc : ContinuousOn (fun t : ℝ => (h (t : ℂ)).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hh.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht))
  rw [integral_withDensity_eq_integral_toReal_smul₀
    ((hc.aemeasurable measurableSet_Icc).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨him, hre⟩ := hr t ht
  rw [ENNReal.toReal_ofReal hre, Complex.real_smul, div_eq_mul_inv]
  congr 1
  apply Complex.ext <;> simp [him]

end LegMeasure

namespace LegSystem
variable {ι : Type} [Fintype ι] (S : LegSystem ι)

/-- The trial measure of the system: the sum of the leg measures. -/
noncomputable def μ : Measure ℂ := ∑ i, legMeasure (S.L i) (S.h i)

theorem finite_μ : IsFiniteMeasure S.μ := by
  unfold LegSystem.μ
  haveI : ∀ i, IsFiniteMeasure (legMeasure (S.L i) (S.h i)) := fun i => legMeasure_finite _ (S.hh i)
  infer_instance

theorem ae_mem_supp : ∀ᵐ s ∂S.μ, s ∈ S.supp := by
  unfold LegSystem.μ
  rw [← Measure.sum_fintype]
  refine Measure.ae_sum_iff.2 fun i => ?_
  filter_upwards [legMeasure_ae_mem_range (S.L i) (S.hh i)] with s hs
  exact Or.inl (mem_iUnion.2 ⟨i, hs⟩)

theorem ae_norm_le : ∃ R : ℝ, ∀ᵐ s ∂S.μ, ‖s‖ ≤ R := by
  obtain ⟨R, hR⟩ := S.isCompact_supp.isBounded.exists_norm_le
  exact ⟨R, S.ae_mem_supp.mono fun s hs => hR s hs⟩

theorem cauchyTransform_μ (hr : ∀ i, RealDensity (S.h i)) {z : ℂ} (hz : z ∉ S.supp) :
    cauchyTransform S.μ z = S.T z := by
  haveI := S.finite_μ
  unfold LegSystem.μ LegSystem.T
  have hint : ∀ i ∈ Finset.univ, Integrable (fun s : ℂ => (z - s)⁻¹) (legMeasure (S.L i) (S.h i)) := by
    intro i _
    haveI := legMeasure_finite (S.L i) (S.hh i)
    have hzr : z ∉ (S.L i).range := fun h => hz (Or.inl (mem_iUnion.2 ⟨i, h⟩))
    have hne : ((S.L i).range).Nonempty := ⟨_, (0 : ℝ), ⟨le_refl _, zero_le_one⟩, rfl⟩
    have hpos : 0 < Metric.infDist z (S.L i).range :=
      ((S.L i).isCompact_range.isClosed.notMem_iff_infDist_pos hne).1 hzr
    refine Integrable.of_bound ((measurable_const.sub measurable_id).inv.aestronglyMeasurable)
      (Metric.infDist z (S.L i).range)⁻¹ ?_
    filter_upwards [legMeasure_ae_mem_range (S.L i) (S.hh i)] with s hs
    rw [norm_inv]
    refine inv_anti₀ hpos ?_
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hs
  rw [cauchyTransform, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact cauchyTransform_legMeasure (S.L i) (S.hh i) (hr i)

end LegSystem


/-! ## The Cauchy representation, items (i)-(iv) in one statement -/

/-- **Cauchy representation.** Let `S` be a leg system with real nonnegative leg densities, `μ = S.μ`
its trial measure, and `G` the physical branch: holomorphic off the support (item (i), `PhysBranch`),
with the Plemelj jump across every leg (item (iii)), the growth bound `EndGrowth` at the isolated points (curve side only: no density bound at the ends), and `G(z) → 0` with
`z G(z) → m` at infinity (item (ii), the form of T3b `inf_eval_proved`).  Then `G = C[μ]` off the
support and `μ(ℂ) = m` (item (iv)). -/
theorem LegSystem.cauchy_representation {ι : Type} [Fintype ι] (S : LegSystem ι)
    (hr : ∀ i, RealDensity (S.h i)) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G S.suppᶜ)
    (hJ : ∀ i (t₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) 1 → GJump (S.L i) (S.h i) G t₀)
    (hend : ∀ a ∈ S.Sg, EndGrowth S G a)
    (hG0 : Tendsto G (cocompact ℂ) (𝓝 0)) {m : ℂ}
    (hinf : Tendsto (fun z => z * G z) (cocompact ℂ) (𝓝 m)) :
    (∀ z ∉ S.supp, G z = cauchyTransform S.μ z) ∧ ((S.μ.real univ : ℝ) : ℂ) = m := by
  haveI := S.finite_μ
  obtain ⟨R, hR⟩ := S.ae_norm_le
  have hGC : ∀ z ∉ S.supp, G z = cauchyTransform S.μ z := fun z hz =>
    S.eq_cauchyTransform hG hJ hend S.μ hR (fun w hw => S.cauchyTransform_μ hr hw) hG0 hz
  refine ⟨hGC, mass_eq_of_residue S.μ hR ?_ hinf⟩
  filter_upwards [S.isCompact_supp.compl_mem_cocompact] with z hz using hGC z hz

/-! ## Interfaces to the curve side (items (ii) and (iii)) -/

/-- **The chart at `∞`.** If near `∞` the branch is `G z = b (1/z)` with `b` holomorphic at `0` and
`b 0 = 0` (the end chart at `∞` of T3b `inf_eval_proved` after the cancellation of the leading terms), then
`G → 0` and `z G z → b'(0)` (the mass `m`). -/
theorem tendsto_of_chart_infty {G b : ℂ → ℂ} (hb : DifferentiableAt ℂ b 0) (hb0 : b 0 = 0)
    (hG : ∀ᶠ z in cocompact ℂ, G z = b z⁻¹) :
    Tendsto G (cocompact ℂ) (𝓝 0) ∧ Tendsto (fun z => z * G z) (cocompact ℂ) (𝓝 (deriv b 0)) := by
  have hco : cocompact ℂ = Bornology.cobounded ℂ := (Metric.cobounded_eq_cocompact (α := ℂ)).symm
  have hinv0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [hco]; exact tendsto_inv₀_cobounded
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hinv0, ?_⟩
    have : ∀ᶠ z in cocompact ℂ, z ≠ 0 := by
      have := (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
      filter_upwards [this] with z hz using hz
    filter_upwards [this] with z hz using inv_ne_zero hz
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun z : ℂ => b z⁻¹) (cocompact ℂ) (𝓝 (b 0)) :=
      hb.continuousAt.tendsto.comp hinv0
    rw [hb0] at h1
    exact h1.congr' (hG.mono fun z hz => hz.symm)
  · have hs := hb.hasDerivAt.tendsto_slope_zero
    have h2 : Tendsto (fun z : ℂ => (z⁻¹)⁻¹ • (b (0 + z⁻¹) - b 0)) (cocompact ℂ) (𝓝 (deriv b 0)) :=
      hs.comp hinv
    refine h2.congr' ?_
    filter_upwards [hG] with z hz
    rw [hz, hb0, zero_add, sub_zero, inv_inv, smul_eq_mul]

/-- The density defined by the sheet exchange: the jump `Gp - Gm = -2πi h/γ'` solved for `h`. -/
noncomputable def jumpDensity (L : AnalyticLeg) (Gp Gm : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(deriv L.γ τ * (Gp (L.γ τ) - Gm (L.γ τ))) / (2 * Real.pi * Complex.I)

/-- `GJump` is the sheet exchange: if the two one-sided continuations of `G` across the leg near `t₀` are
the holomorphic sheets `Gp`, `Gm`, and the density is the jump density, the Plemelj jump holds (by
definition of the density). -/
theorem GJump_of_sheets (L : AnalyticLeg) {h G : ℂ → ℂ} {t₀ : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (ht₀ : (t₀ : ℂ) ∈ V) (hVW : V ⊆ L.W) (hder : ∀ τ ∈ V, deriv L.γ τ ≠ 0) {Gp Gm : ℂ → ℂ}
    (hGp : DifferentiableOn ℂ Gp (L.γ '' V)) (hGm : DifferentiableOn ℂ Gm (L.γ '' V))
    (hup : ∀ τ ∈ V, 0 < τ.im → G (L.γ τ) = Gp (L.γ τ))
    (hdown : ∀ τ ∈ V, τ.im < 0 → G (L.γ τ) = Gm (L.γ τ))
    (hh : ∀ τ ∈ V, h τ = jumpDensity L Gp Gm τ) : GJump L h G t₀ := by
  refine ⟨V, hV, ht₀, hVW, hder, Gp, Gm, hGp, hGm, hup, hdown, fun τ hτ => ?_⟩
  rw [hh τ hτ, jumpDensity]
  have h1 := hder τ hτ
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

/-- **Positivity of the jump density from the exchange.** If on the leg the second sheet is the complex
conjugate of the first (`Gm γ' = conj (Gp γ')`, the sheet exchange) and `Im (Gp γ') ≤ 0` (the sign of the
band), the jump density is real, nonnegative, and equals `|Im (Gp γ')| / π`, the density of `pieceMeasure`. -/
theorem jumpDensity_real (L : AnalyticLeg) {Gp Gm : ℂ → ℂ}
    (hex : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 →
      Gm (L.γ (t : ℂ)) * deriv L.γ (t : ℂ) = (starRingEnd ℂ) (Gp (L.γ (t : ℂ)) * deriv L.γ (t : ℂ)))
    (hsign : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → (Gp (L.γ (t : ℂ)) * deriv L.γ (t : ℂ)).im ≤ 0) :
    RealDensity (jumpDensity L Gp Gm) ∧ ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 →
      (jumpDensity L Gp Gm (t : ℂ)).re = |(Gp (L.γ (t : ℂ)) * deriv L.γ (t : ℂ)).im| / Real.pi := by
  have key : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → jumpDensity L Gp Gm (t : ℂ) =
      ((-(Gp (L.γ (t : ℂ)) * deriv L.γ (t : ℂ)).im / Real.pi : ℝ) : ℂ) := by
    intro t ht
    set w := Gp (L.γ (t : ℂ)) * deriv L.γ (t : ℂ) with hw
    have h1 : deriv L.γ (t : ℂ) * (Gp (L.γ (t : ℂ)) - Gm (L.γ (t : ℂ))) = w - (starRingEnd ℂ) w := by
      rw [← hex t ht, hw]; ring
    unfold jumpDensity
    rw [h1, Complex.sub_conj]
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [key t ht]
    refine ⟨by simp, ?_⟩
    simp only [Complex.ofReal_re]
    have := hsign t ht
    have hp := Real.pi_pos
    rw [neg_div]
    exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg this hp.le)
  · rw [key t ht, Complex.ofReal_re, abs_of_nonpos (hsign t ht), neg_div]

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.LegSystem.cauchy_representation
#print axioms CatalanCore.Uniform.Decay.Machine.LegSystem.exists_entire
#print axioms CatalanCore.Uniform.Decay.Machine.mass_eq_of_residue
