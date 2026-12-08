module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ArcTransforms
public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set Filter MeasureTheory CatalanCore.Uniform.Decay.Class
open scoped BigOperators

theorem AllowedContour.exists_orientedArc {D : ClassDRationalDesign} {pt : ℕ → ℝ} {Γ : Contour}
    (hΓ : AllowedContour D pt Γ) :
    ∃ U : OrientedArc (pt 0) 1, Γ = reflectedContour U.γ := by
  obtain ⟨_, _, γ, hLip, hzero, hpos, ⟨B, _, hcone⟩, ⟨T, hT, p, hp, htail⟩, hΓeq⟩ := hΓ
  refine ⟨{
    γ := γ
    locallyLip := hLip
    start := hzero
    B := B
    cone := ?_
    T := T
    T_pos := hT
    p := p
    d := Complex.I
    p_pos := by simpa using hp
    d_pos := by norm_num
    tail := htail }, hΓeq⟩
  intro t ht
  have him : 0 ≤ (γ t).im := by
    rcases eq_or_lt_of_le ht with he | he
    · subst t
      simp [hzero]
    · exact (hpos t he).le
  simpa only [one_mul, abs_of_nonneg him] using hcone t ht

theorem FarCrossing.scaled_clear {D : ClassDRationalDesign} {x : ℝ} (hx : FarCrossing D x) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ (n : ℝ) * x := by
  filter_upwards [hx, eventually_ge_atTop 1] with n hn hn1
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  refine ⟨hnpos, fun m j he => ?_⟩
  have hc := hn j (-m)
  have heq : x = (((-m : ℤ) : ℝ) - ((D.pole j).offset : ℝ)) / n := by
    apply (eq_div_iff hnR.ne').mpr
    push_cast
    nlinarith [he]
  rw [← heq, sub_self, abs_zero] at hc
  exact (not_le_of_gt (by positivity : (0 : ℝ) < (n : ℝ)⁻¹ ^ 3)) hc

/-- Exact entry transport at every sufficiently large native scale; the curve
is fixed before the scale is chosen. -/
theorem allowed_entry_rep (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) :
    ∃ U : OrientedArc (pt 0) 1, Γ = reflectedContour U.γ ∧
    ∀ᶠ n : ℕ in atTop, ∀ r a b : ℕ,
      (D.entry r a b : ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ t in Ioi (0 : ℝ), D.periodicMoment a b ((n : ℂ) * star (U.γ t)) *
            deriv (fun s => (n : ℂ) * star (U.γ s)) t) -
         ∫ t in Ioi (0 : ℝ), D.periodicMoment a b ((n : ℂ) * U.γ t) *
            deriv (fun s => (n : ℂ) * U.γ s) t) +
        ∑ q ∈ D.residueLabels r ((n : ℝ) * pt 0),
          D.residueWeight r q * D.residueRow a q * D.residueRow b q := by
  obtain ⟨U, hU⟩ := hΓ.exists_orientedArc
  refine ⟨U, hU, ?_⟩
  filter_upwards [hΓ.2.1.scaled_clear] with n hn r a b
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1
  have h := entry_eq_arcs D r a b (mul_neg_of_pos_of_neg hnR hΓ.1) hn.2
    (U.scale n hnR) (U.reflect.scale n hnR)
  simpa only [OrientedArc.scale, OrientedArc.reflect, Complex.ofReal_natCast] using h

end CatalanCore.Uniform.Decay.Machine.Lowner

