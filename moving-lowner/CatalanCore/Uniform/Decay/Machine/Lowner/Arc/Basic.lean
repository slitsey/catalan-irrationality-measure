module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Filter Topology Set

/-- The deck involution of the normalized one-tip upper cover. -/
noncomputable def deck (w : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(-(w : ℂ))⁻¹, UpperHalfPlane.im_inv_neg_coe_pos w⟩

@[simp] theorem coe_deck (w : UpperHalfPlane) :
    (deck w : ℂ) = -(w : ℂ)⁻¹ := by simp [deck]

@[simp] theorem deck_deck (w : UpperHalfPlane) : deck (deck w) = w := by
  apply UpperHalfPlane.ext
  simp [deck]

/-- Projection from the quadratic upper cover to the physical upper half-plane. -/
noncomputable def project (ξ η : ℝ) (w : UpperHalfPlane) : ℂ :=
  (ξ : ℂ) + (η : ℂ) / 2 * ((w : ℂ) - (w : ℂ)⁻¹)

/-- A projection fiber contains a point and its deck mate only. -/
theorem project_eq_iff {ξ η : ℝ} (hη : η ≠ 0) (w v : UpperHalfPlane) :
    project ξ η w = project ξ η v ↔ w = v ∨ w = deck v := by
  constructor
  · intro h
    have hc : (η : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hη) (by norm_num)
    have hs : (w : ℂ) - (w : ℂ)⁻¹ = (v : ℂ) - (v : ℂ)⁻¹ :=
      (mul_left_cancel₀ hc (add_left_cancel h))
    have hf : ((w : ℂ) - (v : ℂ)) * ((w : ℂ) * (v : ℂ) + 1) = 0 := by
      field_simp [w.ne_zero, v.ne_zero] at hs
      linear_combination hs
    rcases mul_eq_zero.mp hf with he | he
    · exact Or.inl (UpperHalfPlane.ext (sub_eq_zero.mp he))
    · right
      apply UpperHalfPlane.ext
      rw [coe_deck]
      apply (mul_right_cancel₀ v.ne_zero)
      have hv : -(v : ℂ)⁻¹ * (v : ℂ) = -1 := by simp [v.ne_zero]
      rw [hv]
      linear_combination he
  · rintro (rfl | rfl)
    · rfl
    · simp only [project, coe_deck, inv_neg, inv_inv]
      congr 2
      ring

/-- The positive imaginary level set, excluding the cubic tip. -/
def PositiveLocus (W : ℂ → ℂ) :=
  {w : ℂ | 0 < w.im ∧ (W w).re = 0 ∧ 0 < (W w).im}

/-- An odd phase separates the two points in every positive-level fiber. -/
theorem project_injOn_positive {W : ℂ → ℂ} {ξ η : ℝ} (hη : η ≠ 0)
    (hodd : ∀ w : UpperHalfPlane, W (deck w) = -W w) :
    Set.InjOn (fun w : {z // z ∈ PositiveLocus W} =>
      project ξ η ⟨w.val, w.property.1⟩) Set.univ := by
  intro w _ v _ h
  rcases (project_eq_iff hη _ _).mp h with he | he
  · exact Subtype.ext (congrArg UpperHalfPlane.coe he)
  · have he' : W w.val = -W v.val := by
      calc W w.val = W (deck (⟨v.val, v.property.1⟩ : UpperHalfPlane)) :=
            congrArg W (congrArg UpperHalfPlane.coe he)
        _ = -W v.val := hodd _
    have him := congrArg Complex.im he'
    simp only [Complex.neg_im] at him
    linarith [w.property.2.2, v.property.2.2]

/-- Noncritical holomorphic points make the level map locally injective. -/
theorem locallyInjective_positive {W : ℂ → ℂ}
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) :
    IsLocallyInjective (fun z : {z // z ∈ PositiveLocus W} => W z.val) := by
  intro z
  let hf := (hW z.val z.property).hasStrictDerivAt.hasStrictFDerivAt_equiv
    (hreg z.val z.property)
  let e := hf.toOpenPartialHomeomorph W
  refine ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val,
    hf.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro a ha b hb hab
  exact Subtype.ext (e.injOn ha hb hab)

/-- Two positive inverse lifts agreeing once agree on a connected parameter set. -/
theorem lifts_eqOn {W : ℂ → ℂ} {D : Set ℝ}
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (hD : IsPreconnected D)
    (g₁ g₂ : ℝ → {z // z ∈ PositiveLocus W})
    (h₁ : ContinuousOn g₁ D) (h₂ : ContinuousOn g₂ D)
    (hlevel : D.EqOn (fun t => W (g₁ t).val) (fun t => W (g₂ t).val))
    {t₀ : ℝ} (ht₀ : t₀ ∈ D) (heq : g₁ t₀ = g₂ t₀) : D.EqOn g₁ g₂ := by
  exact (T2Space.isSeparatedMap (fun z : {z // z ∈ PositiveLocus W} => W z.val)).eqOn_of_comp_eqOn
    (locallyInjective_positive hW hreg) hD h₁ h₂ hlevel ht₀ heq

#print axioms project_eq_iff
#print axioms project_injOn_positive
#print axioms locallyInjective_positive
#print axioms lifts_eqOn

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

