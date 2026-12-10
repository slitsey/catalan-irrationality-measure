module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EP
public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
public import CatalanCore.Uniform.Decay.Machine.Lowner.Presentation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Crossing
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class
open scoped BigOperators

theorem helperOffset_range (D : ClassDRationalDesign) (h : Helper D) :
    1 / 2 ≤ helperOffset D h ∧ helperOffset D h < 1 := by
  have hindex : ((Fintype.equivFin (Helper D) h).val : ℚ) < Fintype.card (Helper D) := by
    exact_mod_cast (Fintype.equivFin (Helper D) h).isLt
  have hnonneg : (0 : ℚ) ≤ (Fintype.equivFin (Helper D) h).val := Nat.cast_nonneg _
  have hden : (0 : ℚ) < 2 * (Fintype.card (Helper D) + 1) := by positivity
  unfold helperOffset
  constructor
  · exact le_add_of_nonneg_right (div_nonneg hnonneg hden.le)
  · have hh : ((Fintype.equivFin (Helper D) h).val : ℚ) / (2 * (Fintype.card (Helper D) + 1)) < 1 / 2 := by
      apply (div_lt_iff₀ hden).mpr
      linarith
    linarith

theorem helperOffset_injective (D : ClassDRationalDesign) : Function.Injective (helperOffset D) := by
  intro a b hab
  have hden : (2 * (Fintype.card (Helper D) + 1) : ℚ) ≠ 0 := by positivity
  have hh : ((Fintype.equivFin (Helper D) a).val : ℚ) = (Fintype.equivFin (Helper D) b).val := by
    unfold helperOffset at hab
    exact (div_left_inj' hden).mp (add_left_cancel hab)
  apply (Fintype.equivFin (Helper D)).injective
  apply Fin.ext
  exact_mod_cast hh

theorem frameOK (D : ClassDRationalDesign) (x₀ : ℝ) : (ep D).FrameOK (resolve D x₀) := by
  constructor
  · intro k cs hcs iv hiv hplace
    simp only [ep, List.mem_append] at hcs
    rcases hcs with hcs | hcs
    · obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hcs
      simp only [helperCosets, List.mem_singleton] at hiv
      subst iv
      simp only [Endpoint.val, resolve_lo, resolve_hi]
      exact min_le_max
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcs
      simp only [probeCosets, List.mem_singleton] at hiv
      subst iv
      exact False.elim (hplace _ _ rfl)
  · constructor
    · intro k p hp hplace
      simp only [ep, Option.getD_some, capacity, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hp
        simp only [Endpoint.val, resolve_lo, resolve_hi]
        exact min_le_max
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
        exact False.elim (hplace _ _ rfl)
    · intro l p hp hplace
      simp only [ep, frozen, List.mem_append] at hp
      rcases hp with (hp | hp) | hp <;>
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp <;>
        exact False.elim (hplace _ _ rfl)

theorem jetOK (D : ClassDRationalDesign) : (ep D).jetOK = true := by
  unfold EP.jetOK
  apply decide_eq_true
  intro k cs hcs
  simp only [ep, List.mem_append] at hcs
  rcases hcs with hcs | hcs <;>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcs <;>
    norm_num

theorem farCrossing_ae (D : ClassDRationalDesign) : ∀ᵐ x₀ ∂volume, FarCrossing D x₀ :=
  ae_goodCrossing D

theorem allowed_weight (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Γ.support,
        ‖(n : ℂ) * (2 * Real.pi * Complex.I)⁻¹ * D.periodicSource ((n : ℂ) * s.1)‖ ≤
          C * (n : ℝ) ^ K * Real.exp (-(2 * Real.pi * n * |s.1.im|)) := by
  obtain ⟨hneg, hfar, γ, hLip, hzero, hpos, ⟨B, hB, hcone⟩, htail, rfl⟩ := hΓ
  obtain ⟨C, hC, K, hbound⟩ := periodicWeight_cone_bound D hB hfar
  refine ⟨C, hC, K, hbound.mono fun n hn s hs => hn s.1 ?_⟩
  obtain ⟨p, hp, t, ht, rfl⟩ := hs
  simp only [reflectedContour, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hcone t (le_of_lt ht)
  · simpa only [ContourPath.site, Complex.star_def, Complex.conj_re, Complex.conj_im, abs_neg] using hcone t (le_of_lt ht)

end CatalanCore.Uniform.Decay.Machine.Lowner



