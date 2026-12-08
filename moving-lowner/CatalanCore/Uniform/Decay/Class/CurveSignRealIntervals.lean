module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Filter Set
open scoped Topology

/-- The real points strictly between two marked ends, possibly at infinity. -/
noncomputable def realOpenInterval (a b : EReal) : Set ℝ :=
  Real.toEReal ⁻¹' Ioo a b

theorem isOpen_realOpenInterval (a b : EReal) : IsOpen (realOpenInterval a b) :=
  isOpen_Ioo.preimage continuous_coe_real_ereal

theorem convex_realOpenInterval (a b : EReal) : Convex ℝ (realOpenInterval a b) :=
  (convex_iff_ordConnected).2 ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le (EReal.coe_le_coe_iff.2 hz.1), (EReal.coe_le_coe_iff.2 hz.2).trans_lt hy.2⟩⟩

/-- The stated level at a marked end is the limit taken on the selected open bank. -/
def realTraceLimit (f : ℝ → ℝ) (a b mark level : EReal) : Prop :=
  Tendsto (fun y : EReal ↦ (f y.toReal : EReal)) (𝓝[Ioo a b] mark) (𝓝 level)

private theorem strict_sign_on_convex {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (nonzero : ∀ x ∈ s, f x ≠ 0) {c : ℝ} (hc : c ∈ s)
    (seed : 0 < f c) : ∀ x ∈ s, 0 < f x := by
  intro x hx
  by_contra! h
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ s, f y = 0 := by
    rcases le_total x c with hxc | hcx
    · have sub := hs.ordConnected.out hx hc
      obtain ⟨y, hy, hz⟩ :=
        intermediate_value_Icc hxc (hf.mono sub) (show (0 : ℝ) ∈ Icc (f x) (f c) from ⟨h, seed.le⟩)
      exact ⟨y, sub hy, hz⟩
    · have sub := hs.ordConnected.out hc hx
      obtain ⟨y, hy, hz⟩ :=
        intermediate_value_Icc' hcx (hf.mono sub) (show (0 : ℝ) ∈ Icc (f x) (f c) from ⟨h, seed.le⟩)
      exact ⟨y, sub hy, hz⟩
  exact nonzero y hy hy0

/-- A single positive value fixes the sign on a bank from which all zeros were excluded. -/
theorem realTrace_positive_of_nonzero {a b : EReal} {f : ℝ → ℝ}
    (hf : ContinuousOn f (realOpenInterval a b))
    (nonzero : ∀ x ∈ realOpenInterval a b, f x ≠ 0)
    {c : ℝ} (hc : c ∈ realOpenInterval a b) (seed : 0 < f c) :
    ∀ x ∈ realOpenInterval a b, 0 < f x :=
  strict_sign_on_convex (convex_realOpenInterval a b) hf nonzero hc seed

/-- A single negative value fixes the sign on a bank from which all zeros were excluded. -/
theorem realTrace_negative_of_nonzero {a b : EReal} {f : ℝ → ℝ}
    (hf : ContinuousOn f (realOpenInterval a b))
    (nonzero : ∀ x ∈ realOpenInterval a b, f x ≠ 0)
    {c : ℝ} (hc : c ∈ realOpenInterval a b) (seed : f c < 0) :
    ∀ x ∈ realOpenInterval a b, f x < 0 := by
  have h := strict_sign_on_convex (convex_realOpenInterval a b) hf.neg
    (fun x hx ↦ neg_ne_zero.mpr (nonzero x hx)) hc (neg_pos.mpr seed)
  exact fun x hx ↦ neg_pos.mp (h x hx)

private theorem continuousOn_of_hasDeriv {s : Set ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ s, HasDerivAt f (g x) x) : ContinuousOn f s :=
  fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt

theorem realTrace_strictMono_of_deriv {a b : EReal} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt f (g x) x)
    (sign : ∀ x ∈ realOpenInterval a b, 0 < g x) :
    StrictMonoOn f (realOpenInterval a b) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_realOpenInterval a b)
    (continuousOn_of_hasDeriv hd)
  · exact fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx ↦ sign x (interior_subset hx)

theorem realTrace_strictAnti_of_deriv {a b : EReal} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt f (g x) x)
    (sign : ∀ x ∈ realOpenInterval a b, g x < 0) :
    StrictAntiOn f (realOpenInterval a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_realOpenInterval a b)
    (continuousOn_of_hasDeriv hd)
  · exact fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx ↦ sign x (interior_subset hx)

/-- On a branch whose exact differential identity is zero, its level is the named level. -/
theorem realTrace_eq_on_identity {a b : EReal} {f : ℝ → ℝ}
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt f 0 x)
    {c : ℝ} (hc : c ∈ realOpenInterval a b) :
    EqOn f (fun _ ↦ f c) (realOpenInterval a b) := by
  have hmono : MonotoneOn f (realOpenInterval a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_realOpenInterval a b)
      (continuousOn_of_hasDeriv (g := fun _ ↦ 0) hd)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn f (realOpenInterval a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_realOpenInterval a b)
      (continuousOn_of_hasDeriv (g := fun _ ↦ 0) hd)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  intro x hx
  rcases le_total x c with h | h
  · exact (hmono hx hc h).antisymm (hanti hx hc h)
  · exact (hanti hc hx h).antisymm (hmono hc hx h)

private theorem interval_point_finite {a b y : EReal} (hy : y ∈ Ioo a b) :
    (y.toReal : EReal) = y :=
  EReal.coe_toReal hy.2.ne_top hy.1.ne_bot

private theorem toReal_maps_interval (a b : EReal) :
    MapsTo EReal.toReal (Ioo a b) (realOpenInterval a b) := by
  intro y hy
  change (y.toReal : EReal) ∈ Ioo a b
  rwa [interval_point_finite hy]

private theorem continuousOn_toReal_interval (a b : EReal) :
    ContinuousOn EReal.toReal (Ioo a b) :=
  EReal.continuousOn_toReal.mono fun _ h ↦ by
    simp [h.1.ne_bot, h.2.ne_top]

private theorem strictMonoOn_endpoint_image {β : Type*} [LinearOrder β]
    [TopologicalSpace β] [OrderTopology β] {f : EReal → β} {a b : EReal} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (hmono : StrictMonoOn f (Ioo a b))
    {lo hi : β} (hlo : Tendsto f (𝓝[Ioo a b] a) (𝓝 lo))
    (hhi : Tendsto f (𝓝[Ioo a b] b) (𝓝 hi)) :
    f '' Ioo a b = Ioo lo hi := by
  have : (𝓝[Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩)
  have : (𝓝[Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩)
  refine Subset.antisymm ?_ (isPreconnected_Ioo.intermediate_value_Ioo
    (l₁ := 𝓝[Ioo a b] a) (l₂ := 𝓝[Ioo a b] b) inf_le_right inf_le_right hf hlo hhi)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hay, hyx⟩ := exists_between hx.1
  obtain ⟨z, hxz, hzb⟩ := exists_between hx.2
  have hy : y ∈ Ioo a b := ⟨hay, hyx.trans hx.2⟩
  have hz : z ∈ Ioo a b := ⟨hx.1.trans hxz, hzb⟩
  have hyl : lo ≤ f y := le_of_tendsto hlo (by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hay).filter_mono nhdsWithin_le_nhds] with t ht hty
    exact (hmono ht hy hty).le)
  have hzh : f z ≤ hi := ge_of_tendsto hhi (by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_gt_nhds hzb).filter_mono nhdsWithin_le_nhds] with t ht hzt
    exact (hmono hz ht hzt).le)
  exact ⟨hyl.trans_lt (hmono hy hx hyx), (hmono hx hz hxz).trans_le hzh⟩

/-- An increasing bank takes exactly the levels strictly between its two marked limits. -/
theorem realTrace_increasing_level_range {f : ℝ → ℝ} {a b left right : EReal}
    (hab : a < b) (hf : ContinuousOn f (realOpenInterval a b))
    (hmono : StrictMonoOn f (realOpenInterval a b))
    (hleft : realTraceLimit f a b a left) (hright : realTraceLimit f a b b right) :
    f '' realOpenInterval a b = {l : ℝ | left < (l : EReal) ∧ (l : EReal) < right} := by
  have hcont := continuous_coe_real_ereal.continuousOn.comp
    (hf.comp (continuousOn_toReal_interval a b) (toReal_maps_interval a b))
    (mapsTo_univ _ _)
  have hstrict : StrictMonoOn (fun y : EReal ↦ (f y.toReal : EReal)) (Ioo a b) := by
    intro y hy z hz hyz
    apply EReal.coe_lt_coe_iff.2 (hmono (toReal_maps_interval a b hy) (toReal_maps_interval a b hz) ?_)
    exact EReal.coe_lt_coe_iff.1 (by rwa [interval_point_finite hy, interval_point_finite hz])
  have h := strictMonoOn_endpoint_image hab hcont hstrict hleft hright
  ext l
  change (∃ x ∈ realOpenInterval a b, f x = l) ↔ (l : EReal) ∈ Ioo left right
  rw [← h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x : EReal), hx, by simp only [Function.comp_apply, EReal.toReal_coe]⟩
  · rintro ⟨x, hx, hlevel⟩
    exact ⟨x.toReal, toReal_maps_interval a b hx, EReal.coe_injective hlevel⟩

/-- A decreasing bank takes exactly the levels strictly between its reversed marked limits. -/
theorem realTrace_decreasing_level_range {f : ℝ → ℝ} {a b left right : EReal}
    (hab : a < b) (hf : ContinuousOn f (realOpenInterval a b))
    (hanti : StrictAntiOn f (realOpenInterval a b))
    (hleft : realTraceLimit f a b a left) (hright : realTraceLimit f a b b right) :
    f '' realOpenInterval a b = {l : ℝ | right < (l : EReal) ∧ (l : EReal) < left} := by
  have hc : ContinuousOn f (realOpenInterval a b) := hf
  have h := realTrace_increasing_level_range (f := fun x ↦ -f x) (left := -left) (right := -right)
    hab hc.neg (fun _ hx _ hy hxy ↦ neg_lt_neg (hanti hx hy hxy))
    (by simpa [realTraceLimit, Function.comp_def] using
      (continuous_neg.continuousAt.tendsto.comp hleft))
    (by simpa [realTraceLimit, Function.comp_def] using
      (continuous_neg.continuousAt.tendsto.comp hright))
  ext l
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : -f x ∈ (fun y ↦ -f y) '' realOpenInterval a b := ⟨x, hx, rfl⟩
    rw [h] at hx'
    simpa [EReal.coe_neg, and_comm] using hx'
  · intro hl
    have hl' : -l ∈ (fun y ↦ -f y) '' realOpenInterval a b := by
      rw [h]
      simpa [EReal.coe_neg, and_comm] using hl
    obtain ⟨x, hx, hlevel⟩ := hl'
    exact ⟨x, hx, neg_injective hlevel⟩

/-- The inequalities on the two sides of a crossing follow from its unique position. -/
theorem realTrace_crossing_signs {s : Set ℝ} {f : ℝ → ℝ} (hmono : StrictMonoOn f s)
    {c : ℝ} (hc : c ∈ s) :
    ∀ x ∈ s, (f x < f c ↔ x < c) ∧ (f c < f x ↔ c < x) :=
  fun _ hx ↦ ⟨hmono.lt_iff_lt hx hc, hmono.lt_iff_lt hc hx⟩

end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_increasing_level_range
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_decreasing_level_range
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_eq_on_identity
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_crossing_signs
