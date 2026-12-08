module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ArcSigmaFinite
public import CatalanCore.Uniform.Decay.Machine.Lowner.ReferencePaths
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory CatalanCore.Uniform.Decay.Class

theorem vertical_tail_bounded_preimage {γ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (b : ℂ)
    (htail : ∀ t ≥ T, γ t = b + ((t-T : ℝ) : ℂ)*Complex.I) :
    ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t > (0 : ℝ), ‖γ t‖ ≤ R → t ≤ L := by
  intro R
  refine ⟨T+max 0 (R+|b.im|), by positivity, ?_⟩
  intro t ht hnorm
  by_cases htT : t ≤ T
  · exact htT.trans (by linarith [le_max_left 0 (R+|b.im|)])
  · have he : (γ t).im = b.im+(t-T) := by rw [htail t (le_of_not_ge htT)]; simp
    have hh := (le_abs_self (γ t).im).trans (Complex.abs_im_le_norm (γ t))
    have hh' : t ≤ T+(R+|b.im|) := by linarith [neg_abs_le b.im]
    exact hh'.trans (by linarith [le_max_right 0 (R+|b.im|)])

theorem reflectedContour_sigmaFinite {γ : ℝ → ℂ} (hγ : LocallyLipschitzOn (Ici 0) γ)
    (hb : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t > (0 : ℝ), ‖γ t‖ ≤ R → t ≤ L) :
    SigmaFinite (reflectedContour γ).measure := by
  let p : ContourPath := {γ := γ, J := Ioi 0, bank := 0}
  let q : ContourPath := {γ := fun t => star (γ t), J := Ioi 0, bank := 0}
  haveI : SigmaFinite p.measure := path_sigmaFinite hγ hb
  have hstar : LocallyLipschitzOn (Ici 0) (fun t => star (γ t)) :=
    by
      intro t ht
      obtain ⟨K,u,hu,hK⟩ := hγ ht
      refine ⟨1*K,u,hu,?_⟩
      simpa only [Function.comp_def, Complex.star_def] using
        Complex.isometry_conj.lipschitzWith.comp_lipschitzOnWith hK
  haveI : SigmaFinite q.measure := path_sigmaFinite hstar (by simpa only [norm_star] using hb)
  have he : (reflectedContour γ).measure = p.measure+q.measure := by
    simp [Contour.measure, reflectedContour, p, q]
  rw [he]
  infer_instance

theorem allowed_measure_sigmaFinite (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) : SigmaFinite Γ.measure := by
  obtain ⟨γ,hγ,h0,hpos,hcone,⟨T,hT,b,hb,htail⟩,rfl⟩ := hΓ.2.2
  exact reflectedContour_sigmaFinite hγ (vertical_tail_bounded_preimage hT.le b htail)

#print axioms allowed_measure_sigmaFinite
end CatalanCore.Uniform.Decay.Machine.Lowner

