module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set

/-- An increasing vertical trace has one interior level point exactly when its
two endpoint values strictly straddle the selected level. -/
theorem verticalLevel_iff_increasing {f : ℝ → ℝ} {a b level : ℝ} (hab : a < b)
    (continuous : ContinuousOn f (Icc a b)) (increasing : StrictMonoOn f (Icc a b)) :
    (∃! y : ℝ, y ∈ Ioo a b ∧ f y = level) ↔ f a < level ∧ level < f b := by
  constructor
  · rintro ⟨y, ⟨hy, hlevel⟩, _⟩
    have hclosed : y ∈ Icc a b := ⟨hy.1.le, hy.2.le⟩
    exact ⟨hlevel ▸ increasing ⟨le_rfl, hab.le⟩ hclosed hy.1,
      hlevel ▸ increasing hclosed ⟨hab.le, le_rfl⟩ hy.2⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨y, hy, hyvalue⟩ := intermediate_value_Icc hab.le continuous
      (show level ∈ Icc (f a) (f b) from ⟨hlo.le, hhi.le⟩)
    have hyOpen : y ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
      · rintro rfl
        exact hlo.ne hyvalue
      · rintro rfl
        exact hhi.ne hyvalue.symm
    refine ⟨y, ⟨hyOpen, hyvalue⟩, ?_⟩
    rintro t ⟨ht, htvalue⟩
    exact increasing.injOn ⟨ht.1.le, ht.2.le⟩ hy (htvalue.trans hyvalue.symm)

/-- The same test with the orientation of the vertical trace reversed. -/
theorem verticalLevel_iff_decreasing {f : ℝ → ℝ} {a b level : ℝ} (hab : a < b)
    (continuous : ContinuousOn f (Icc a b)) (decreasing : StrictAntiOn f (Icc a b)) :
    (∃! y : ℝ, y ∈ Ioo a b ∧ f y = level) ↔ f b < level ∧ level < f a := by
  have increasing : StrictMonoOn (fun y => -f y) (Icc a b) :=
    fun _ hy _ hz hyz => neg_lt_neg (decreasing hy hz hyz)
  have hcont : ContinuousOn (fun y => -f y) (Icc a b) := continuous.neg
  have h := verticalLevel_iff_increasing (f := fun y => -f y) (level := -level) hab hcont increasing
  have reversed : (∃! y : ℝ, y ∈ Ioo a b ∧ f y = level) ↔ level < f a ∧ f b < level := by
    simpa only [neg_inj, neg_lt_neg_iff] using h
  exact reversed.trans and_comm

/-- Strict vertical derivatives supply the monotonicity required by the strip test. -/
theorem verticalMonotone_of_positive {f : ℝ → ℝ} {a b : ℝ}
    (continuous : ContinuousOn f (Icc a b))
    (positive : ∀ y ∈ Ioo a b, 0 < deriv f y) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) continuous (by simpa only [interior_Icc] using positive)

/-- Strict negative vertical derivatives use the opposite order. -/
theorem verticalAntitone_of_negative {f : ℝ → ℝ} {a b : ℝ}
    (continuous : ContinuousOn f (Icc a b))
    (negative : ∀ y ∈ Ioo a b, deriv f y < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) continuous (by simpa only [interior_Icc] using negative)

/-- In an increasing slice the unique zero separates the two strict sign sectors. -/
theorem verticalLevel_sign_increasing {f : ℝ → ℝ} {a b level crossing : ℝ}
    (increasing : StrictMonoOn f (Icc a b)) (hcross : crossing ∈ Icc a b)
    (hlevel : f crossing = level) {y : ℝ} (hy : y ∈ Icc a b) :
    (f y < level ↔ y < crossing) ∧ (level < f y ↔ crossing < y) := by
  rw [← hlevel]
  exact ⟨increasing.lt_iff_lt hy hcross, increasing.lt_iff_lt hcross hy⟩


/-- A finite left section can be approached through a strip from the right.
This definition tracks only cluster ordinates of the actual continuous level graph. -/
def leftSectionCluster (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {y | ∀ ε > 0, ∃ x ∈ Ioo a b, x < a + ε ∧ |f x - y| < ε}

/-- Any two distinct finite cluster ordinates force the entire intervening
section interval to be a cluster set, by the intermediate value theorem. -/
theorem leftSectionCluster_ordConnected {f : ℝ → ℝ} {a b : ℝ}
    (continuous : ContinuousOn f (Ioo a b)) :
    OrdConnected (leftSectionCluster f a b) := by
  apply ordConnected_of_Ioo
  intro y₁ hy₁ y₂ hy₂ _ y hy
  change ∀ ε > 0, ∃ x ∈ Ioo a b, x < a + ε ∧ |f x - y| < ε
  intro ε hε
  let δ := min ε (min (y - y₁) (y₂ - y))
  have hδ : 0 < δ := lt_min hε (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ₁ : δ ≤ y - y₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ y₂ - y := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x₁, hx₁, hn₁, hf₁⟩ := hy₁ δ hδ
  obtain ⟨x₂, hx₂, hn₂, hf₂⟩ := hy₂ δ hδ
  have hlow : f x₁ < y := by linarith [(abs_lt.mp hf₁).2]
  have hhigh : y < f x₂ := by linarith [(abs_lt.mp hf₂).1]
  let I := Ioo a (min b (a + δ))
  have h₁ : x₁ ∈ I := ⟨hx₁.1, lt_min hx₁.2 hn₁⟩
  have h₂ : x₂ ∈ I := ⟨hx₂.1, lt_min hx₂.2 hn₂⟩
  have hsub : I ⊆ Ioo a b := Ioo_subset_Ioo_right (min_le_left _ _)
  obtain ⟨x, hx, heq⟩ := (isPreconnected_Ioo : IsPreconnected I).intermediate_value h₁ h₂
    (continuous.mono hsub) (show y ∈ Icc (f x₁) (f x₂) from ⟨hlow.le, hhigh.le⟩)
  exact ⟨x, hsub hx, hx.2.trans_le ((min_le_right _ _).trans (by linarith)),
    by simpa only [heq, sub_self, abs_zero] using hε⟩

/-- A continuous level on a connected open sector has the sign of its seed. -/
theorem sign_on_preconnected_sector {X : Type*} [TopologicalSpace X]
    {u : X → ℝ} {S : Set X} {x : X} {level : ℝ} (connected : IsPreconnected S)
    (continuous : ContinuousOn u S) (noLevel : ∀ y ∈ S, u y ≠ level) (hx : x ∈ S) :
    ((level < u x) → ∀ y ∈ S, level < u y) ∧
    ((u x < level) → ∀ y ∈ S, u y < level) := by
  constructor
  · intro hseed y hy
    by_contra! hbad
    obtain ⟨z, hz, heq⟩ := connected.intermediate_value hy hx continuous
      (show level ∈ Icc (u y) (u x) from ⟨hbad, hseed.le⟩)
    exact noLevel z hz heq
  · intro hseed y hy
    by_contra! hbad
    obtain ⟨z, hz, heq⟩ := connected.intermediate_value hx hy continuous
      (show level ∈ Icc (u x) (u y) from ⟨hseed.le, hbad⟩)
    exact noLevel z hz heq


end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.verticalLevel_iff_increasing
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.verticalLevel_iff_decreasing
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.verticalLevel_sign_increasing

