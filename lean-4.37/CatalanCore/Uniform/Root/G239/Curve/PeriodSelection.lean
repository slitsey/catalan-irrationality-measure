module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Set
/-- IVT on a closed subinterval of the existing family parameter, without
    changing the family or requiring endpoint signs outside this interval. -/
theorem exists_family_zero_between (f : NodeParameter → ℝ) (hf : Continuous f)
    (a b : NodeParameter) (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ t : NodeParameter, f t = 0 ∧ a ≤ t ∧ t ≤ b := by
  have habR : (a : ℝ) ≤ (b : ℝ) := hab
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun s => (1-s.val)*a.val+s.val*b.val
  have hgBounds (s : Set.Icc (0 : ℝ) 1) : a.val ≤ g s ∧ g s ≤ b.val := by
    have h1 := mul_nonneg s.property.1 (sub_nonneg.mpr habR)
    have h2 := mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr habR)
    dsimp [g]
    constructor <;> nlinarith
  let γ : Set.Icc (0 : ℝ) 1 → NodeParameter := fun s =>
    ⟨g s,a.property.1.trans (hgBounds s).1,(hgBounds s).2.trans b.property.2⟩
  have hγ : Continuous γ := by
    dsimp [γ]
    exact (show Continuous g by dsimp [g]; fun_prop).subtype_mk _
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isPreconnected_Icc : IsPreconnected (Set.Icc (0 : ℝ) 1))
  have ha' : f (γ ⟨0,by norm_num⟩) ≤ 0 := by simpa [γ,g] using ha
  have hb' : 0 ≤ f (γ ⟨1,by norm_num⟩) := by simpa [γ,g] using hb
  obtain ⟨s,hs⟩ := intermediate_value_univ
    (⟨0,by norm_num⟩ : Set.Icc (0 : ℝ) 1) (⟨1,by norm_num⟩ : Set.Icc (0 : ℝ) 1)
    (hf.comp hγ) ⟨ha',hb'⟩
  exact ⟨γ s,hs,(hgBounds s).1,(hgBounds s).2⟩
#print axioms exists_family_zero_between
end CatalanCore.Uniform.Root.G239.Curve
