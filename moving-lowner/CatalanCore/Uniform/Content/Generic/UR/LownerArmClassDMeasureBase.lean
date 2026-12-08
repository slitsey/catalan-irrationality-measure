module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureNativeBase
public import CatalanCore.Uniform.Decay.Class.ClassDNV
public import CatalanCore.Uniform.Measure.ContentDecay

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset CatalanCore.Uniform
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Support

/-- Restrict the existing carrier polynomials to positive native steps. -/
noncomputable def classDPositiveFamily (F : ClassDDesign) : PolyFamily :=
  { F.familyOf with Adm := fun i => 0 < i.1 ∧ F.familyOf.Adm i }

/-- Structural identification of the actual recentered carrier with the arm descriptor. -/
structure ClassDArmBinding (D : TranslatedArmDesign) (F : ClassDDesign) where
  stride_eq : F.stride = D.stride
  common_eq : ∀ j, (F.geometry j).C = Finset.range (D.stride * j)
  depth_le : ∀ j, F.depth j ≤ D.depth
  mode : F.familyOf.ι → TranslatedArmMode
  mode_mem : ∀ i, (classDPositiveFamily F).Adm i → mode i ∈ D.modes
  polynomial_eq : ∀ i, (classDPositiveFamily F).Adm i →
    F.familyOf.Q i = armMemberPolynomial D (mode i) (F.nativeScale i) (F.deleted i).toList

private theorem classD_arm_ray {D : TranslatedArmDesign} {F : ClassDDesign}
    (A : ClassDArmBinding D F) (i : F.familyOf.ι) (hi : (classDPositiveFamily F).Adm i) :
    F.nativeScale i = armScale D (i.1 - 1) := by
  have hp : 0 < i.1 := hi.1
  change F.stride * i.1 = D.stride * (i.1 - 1 + 1)
  rw [A.stride_eq, Nat.sub_add_cancel hp]

private theorem classD_arm_deleted {D : TranslatedArmDesign} {F : ClassDDesign}
    (A : ClassDArmBinding D F) (i : F.familyOf.ι) (hi : (classDPositiveFamily F).Adm i) :
    (F.deleted i).toList.length ≤ D.depth ∧
      ∀ j ∈ (F.deleted i).toList, j < F.nativeScale i := by
  constructor
  · rw [Finset.length_toList]
    exact (F.deleted_card_le i hi.2).trans (A.depth_le i.1)
  · intro j hj
    have hc := Finset.sdiff_subset (Finset.mem_toList.mp hj : j ∈ F.deleted i)
    rw [A.common_eq i.1] at hc
    simpa only [ClassDDesign.nativeScale, A.stride_eq] using Finset.mem_range.mp hc

private theorem classD_arm_degree {D : TranslatedArmDesign} {F : ClassDDesign}
    (A : ClassDArmBinding D F) (i : F.familyOf.ι) :
    (classDPositiveFamily F).deg i ≤ F.nativeScale i := by
  change i.2.card ≤ F.nativeScale i
  rw [← F.card_common]
  calc
    (F.common i).card ≤ (F.geometry i.1).C.card := Finset.card_le_card (F.common_subset i)
    _ = F.nativeScale i := by rw [A.common_eq, Finset.card_range, ClassDDesign.nativeScale, A.stride_eq]

/-- The N02 window on positive steps, on the same physical scale. -/
theorem classD_positive_nvWindow (F : ClassDDesign) (step : F.LownerStep)
    {μ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    NVWindow (classDPositiveFamily F) F.nativeScale μ a b := by
  have h := classD_nvWindow_of_lownerStep F step (μ := μ) ha hab
  filter_upwards [h, eventually_gt_atTop (1 : ℕ)] with q hq hq₁
  intro p hp
  obtain ⟨i, hi, hlo, hhi, hne⟩ := hq p hp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq₁
  have hx : 0 < a * Real.log (q : ℝ) := mul_pos ha (Real.log_pos hqR)
  have hpos : 0 < i.1 := by
    by_contra! h
    have hz : i.1 = 0 := Nat.eq_zero_of_le_zero h
    change a * Real.log (q : ℝ) ≤ ((F.stride * i.1 : ℕ) : ℝ) at hlo
    rw [hz, mul_zero, Nat.cast_zero] at hlo
    exact hx.not_ge hlo
  exact ⟨i, ⟨hpos, hi⟩, hlo, hhi, hne⟩

#print axioms classD_positive_nvWindow

end CatalanCore.Uniform.Content.Generic.UR
