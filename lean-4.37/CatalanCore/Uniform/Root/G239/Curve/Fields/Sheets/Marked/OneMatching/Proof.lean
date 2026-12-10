module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Simple
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

/-- The marks at `1` follow from the right ordering of the sheets; the proof is in `OneMatching/`. -/
theorem oneMatching_marks_of_right_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z = 0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (h0 : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
      (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k : ℂ)))
    (hbeta : ∀ x ∈ e.interval 6, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    ∀ k, Tendsto (fun z : ℂ => (z-1)*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ))
      (𝓝 ((![P.h0/P.n0,P.h0/P.n0,0,-AlgebraicData.b2 P] : Fin 4 → ℝ) k : ℂ)) := by
  have hp := oneMatching_zero_positive_pair h r hra hrq hri h0
  obtain ⟨hp0,hp1⟩ := oneMatching_repeated_one_profiles h r hra hrq hri hp hbeta
  obtain ⟨c,hc,hf⟩ := finite_residues_factorized h true r (fun k => (hra k).continuousOn) hrq hri
  have hL (k : Fin 4) : Tendsto (fun z : ℂ => (z-1)*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 (c k)) := by
    simpa only [finitePole,ite_true] using (hc k).2
  haveI := upper_real_nhds_neBot 1
  have hc0 : c 0=(AlgebraicData.a2 P : ℂ)/2 := tendsto_nhds_unique (hL 0) hp0
  have hc1 : c 1=(AlgebraicData.a2 P : ℂ)/2 := tendsto_nhds_unique (hL 1) hp1
  have hc' (k : Fin 4) : (finitePolePolynomial d true 1).IsRoot (c k) ∧
      Tendsto (fun z : ℂ => (z-1)*r k z) (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 (c k)) :=
    ⟨by simpa [finitePole] using (hc k).1,hL k⟩
  obtain ⟨hc2,hc3⟩ := oneMatching_simple_one_values h r hra hrq hri hinfty c hc'
    (by simpa [finitePolePolynomial,finitePole] using hf) hc0 hc1
  have hq : (AlgebraicData.a2 P : ℂ)/2= (((P.h0 : ℝ)/P.n0 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [AlgebraicData.a2] <;> ring
  intro k
  fin_cases k
  · simpa [hq] using hp0
  · simpa [hq] using hp1
  · simpa [hc2] using hL 2
  · simpa [hc3] using hL 3

#print axioms oneMatching_marks_of_right_order

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
