module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Geometry

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set Filter Topology MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.WeakGas
open SolvesAux PathAux BallArcAux
open scoped NNReal

noncomputable def idealGap (D : ClassDRationalDesign) (σ : Measure ℂ) (L : ℝ) : ℂ → ℝ :=
  fun z => chargeField D σ z - 2*L

theorem chargeCurve_siteField (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x : ℝ) (Γ : Contour) (t : ℝ) :
    siteField D (chargeCurve D σ L δ dd x Γ) 0 t = chargeField D σ (t : ℂ) := by
  simp only [siteField, atomField_re D (resolve D x), frozen_potential, chargeCurve_plane,
    zero_mul, add_zero, chargeField, Complex.ofReal_im, abs_zero, mul_zero, zero_add]

theorem chargeCurve_u (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x : ℝ) (Γ : Contour) (k : Fin (ep D).nSp) (z : ℂ) :
    (chargeCurve D σ L δ dd x Γ).u k z = idealGap D σ L z+δ := by
  change chargeField D σ z - (2*L-δ) = chargeField D σ z - 2*L+δ
  ring

theorem reflected_nonnegative {G : ℂ → ℝ} (hsym : ∀ z, G (star z) = G z)
    {γ : ℝ → ℂ} {δ : ℝ}
    (hlev : ∀ s ∈ (reflectedContour γ).support, 0 ≤ s.1.im → 0 ≤ G s.1+δ) :
    ∀ s ∈ (reflectedContour γ).support, 0 ≤ G s.1+δ := by
  have hg : ∀ t > (0 : ℝ), 0 ≤ G (γ t)+δ := by
    intro t ht
    by_cases hi : 0 ≤ (γ t).im
    · apply hlev (γ t,0,0)
      · refine ⟨pathOn γ (Ioi 0), ?_, t, ht, rfl⟩
        simp [reflectedContour, pathOn]
      · exact hi
    · have hh := hlev (star (γ t),0,0) (by
        refine ⟨pathOn (fun t => star (γ t)) (Ioi 0), ?_, t, ht, rfl⟩
        simp [reflectedContour, pathOn]) (by
          change 0 ≤ (star (γ t)).im
          simp only [Complex.star_def, Complex.conj_im]
          linarith)
      simpa only [hsym] using hh
  rintro s ⟨p, hp, t, ht, rfl⟩
  simp only [reflectedContour, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hg t ht
  · change 0 ≤ G (star (γ t))+δ
    rw [hsym]
    exact hg t ht

/-- Assembly of every Solves field. The capacity bound is the internal deficit
interface, to be discharged by the moving-crossing deficit theorem. -/
theorem chargeCurve_solves (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x ρ : ℝ) (Γ : Contour) {b A : ℝ} (hball : BallMajA σ b A 1)
    (hmass : σ.real univ = (D.blocks.totalMass : ℝ))
    (hG : UpperEscapeHypotheses (idealGap D σ L))
    (hsym : ∀ z, idealGap D σ L (star z) = idealGap D σ L z)
    {K : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith K γ) (hΓ : Γ = reflectedContour γ)
    {y T : ℝ} (hT : 0 < T) (htail : ∀ t ≥ T, γ t = (y : ℂ)+(t : ℂ)*Complex.I)
    (hlevel : ∀ s ∈ Γ.support, 0 ≤ s.1.im → 0 ≤ idealGap D σ L s.1+δ)
    (hdd : capacityDeficit D (chargeCurve D σ L δ dd x Γ) ρ ≤ dd) :
    (chargeCurve D σ L δ dd x Γ).Solves ρ 1 (countError D) := by
  let C := chargeCurve D σ L δ dd x Γ
  have hmap : ∀ p k, (ep D).maps p k = none := by intro p k; rfl
  have hdefine := chargeCurve_defined D σ L δ dd x Γ
  have hballs : ∀ p k, BallMajA (C.plane p k) b A 1 := by
    intro p k
    change BallMajA ((chargeCurve D σ L δ dd x Γ).plane p k) b A 1
    rw [chargeCurve_plane]
    exact hball
  have hcont : Continuous (fun t : ℝ => siteField D C 0 t) := by
    have hreal : Continuous (fun t : ℝ => idealGap D σ L (t : ℂ)) :=
      hG.continuous.comp_continuous Complex.continuous_ofReal (fun t => by simp)
    have he : (fun t : ℝ => siteField D C 0 t) = fun t : ℝ => idealGap D σ L (t : ℂ)+2*L := by
      funext t
      rw [chargeCurve_siteField]
      unfold idealGap
      ring
    rw [he]
    exact hreal.add continuous_const
  refine ⟨C.ofCharge_equations hmap hdefine (fun _ => hmass) hballs, ?_, ?_⟩
  · intro k
    have hn : ∀ s ∈ Γ.support, 0 ≤ idealGap D σ L s.1+δ := by
      rw [hΓ] at hlevel ⊢
      exact reflected_nonnegative hsym hlevel
    filter_upwards [Γ.measure_ae_support] with s hs
    rw [chargeCurve_u]
    have hb : (ep D).bankField k s = 0 := by simp [EP.bankField, Species.stripInc, ep]
    rw [hb, add_zero]
    exact hn s hs
  · refine ⟨C.ofCharge_integrable hmap hdefine hballs, C.ofCharge_continuousOff hmap hdefine hballs,
      C.ofCharge_ball hballs, ?_, regular_sites D C, ?_, regular_apart D C⟩
    · have hd : 0 ≤ defectBound (ep D).chargeR (countError D) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have ht := tails_from_expansion hG hsym δ hd hγ hT htail
      refine ⟨1, zero_lt_one, fun k => ?_⟩
      rw [← hΓ] at ht
      change Integrable (fun s : Site => Real.exp (-1 * ((chargeCurve D σ L δ dd x Γ).u k s.1 +
        (ep D).bankField k s)) * ∏ p, (1+‖(ep D).image p k s‖)^defectBound (ep D).chargeR (countError D)) Γ.measure
      have he : (fun s : Site => Real.exp (-1 * ((chargeCurve D σ L δ dd x Γ).u k s.1 +
          (ep D).bankField k s)) * ∏ p, (1+‖(ep D).image p k s‖)^defectBound (ep D).chargeR (countError D)) =
          weight (fun z => idealGap D σ L z+δ) (defectBound (ep D).chargeR (countError D)) := by
        funext s
        have hb : (ep D).bankField k s = 0 := by simp [EP.bankField, Species.stripInc, ep]
        rw [hb, add_zero, neg_one_mul, chargeCurve_u, Fintype.prod_subsingleton _ (0 : Fin (ep D).nPl)]
        rfl
      rw [he]
      exact ht
    · apply regular_deficit_of_continuous D x C rfl ρ (fun _ _ _ _ => hcont.continuousOn)
      exact hdd

end CatalanCore.Uniform.Decay.Machine.Lowner
