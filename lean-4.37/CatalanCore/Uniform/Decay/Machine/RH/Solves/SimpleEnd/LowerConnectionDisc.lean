module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperConnectionDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.BandTransfer
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperMatchingDisc
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.lower_connection_disc {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ∀ o : Offset P,
      ∀ z ∈ ball (endpointCentre C k : ℂ) r,
        finiteCorrectedUpper E j t χ o z = expectedLowerRaw E j t χ o z*
          Beta.jump (Beta.tuple P j o) t χ (endpointCentre C k) z := by
  obtain ⟨q,hq,hqB,hupper⟩ := B.upper_connection_disc hP
  obtain ⟨s,hs,hsB,hlower⟩ := B.expectedLowerRaw_analytic_disc
  obtain ⟨hm,h0,h1⟩ := endpointCentre_regular C k
  obtain ⟨u,hu,hreg,hjump⟩ := common_raw_jump_disc hm h0 h1
  obtain ⟨v,hv,hcorr⟩ := firstCorrection_common_disc C k
  have hneg : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), k = 1 → z.re < 0 := by
    by_cases hk : k = 1
    · subst k
      change ∀ᶠ z : ℂ in 𝓝 (C.cb : ℂ), (1 : Fin 6) = 1 → z.re < 0
      have hmem : ∀ᶠ z : ℂ in 𝓝 (C.cb : ℂ), z.re < 0 :=
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
          (show (C.cb : ℂ).re < 0 by simpa only [Complex.ofReal_re] using C.order.2.2.1)
      exact hmem.mono (fun _ hz _ => hz)
    · exact Eventually.of_forall (fun _ h => False.elim (hk h))
  have he : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ),
      z ∈ ball (endpointCentre C k : ℂ) q ∧ z ∈ ball (endpointCentre C k : ℂ) s ∧
      z ∈ ball (endpointCentre C k : ℂ) u ∧ z ∈ ball (endpointCentre C k : ℂ) v ∧
      firstLensRegion D k z ∧ (k = 1 → z.re < 0) := by
    filter_upwards [ball_mem_nhds _ hq,ball_mem_nhds _ hs,ball_mem_nhds _ hu,
      ball_mem_nhds _ hv,endpoint_first_lenses hD k,hneg] with z hzq hzs hzu hzv hfirst hn
    exact ⟨hzq,hzs,hzu,hzv,hfirst,hn⟩
  obtain ⟨w,hw,hwsub⟩ := Metric.mem_nhds_iff.mp he
  let r := min B.radius w
  have hr : 0 < r := lt_min B.radius_pos hw
  have hrB : r ≤ B.radius := min_le_left _ _
  refine ⟨r,hr,hrB,?_⟩
  intro j t ht χ o
  have ht0 : t ≠ 0 := by intro hh; simp [hh] at ht
  have hp (z : ℂ) (hz : z ∈ ball (endpointCentre C k : ℂ) r) :=
    hwsub (ball_subset_ball (min_le_right B.radius w) hz)
  apply analytic_eq_of_band C k hr
  · intro z hz
    exact (B.finiteUpper_analytic j ht o (ball_subset_ball hrB hz)).mul (hcorr j χ o z (hp z hz).2.2.2.1)
  · intro z hz
    exact (hlower j t ht0 χ o z (hp z hz).2.1).mul ((hjump (Beta.tuple P j o) t χ).1 z (hp z hz).2.2.1)
  · intro x hx hband
    have hU := hupper j t ht χ o x (hp x hx).1
    have hT := B.opened_frame_band_transfer hP hD j ht χ o (ball_subset_ball hrB hx) hband
      (hp x hx).2.2.2.2.1 (by simpa only [Complex.ofReal_re] using (hp x hx).2.2.2.2.2)
    have hh := congrArg (fun M : Mat => M*(frozenUpperLens P k j t χ o x)⁻¹) (hU.trans hT)
    have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (frozenUpperLens_unit P k j t χ o x))
    simp only [Matrix.mul_assoc,hi,Matrix.mul_one] at hh
    rw [((hjump (Beta.tuple P j o) t χ).2 x (hp x hx).2.2.1 x)] at hh
    exact hh

theorem EndDisc.lower_raw_frame_disc {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ∀ o : Offset P,
      ∀ z ∈ ball (endpointCentre C k : ℂ) r, z.im < 0 →
        finiteRawFrame E j t χ o z = expectedLowerRaw E j t χ o z := by
  obtain ⟨r,hr,hrB,hconn⟩ := B.lower_connection_disc hP hD
  refine ⟨r,hr,hrB,?_⟩
  intro j t ht χ o z hz him
  simp only [finiteRawFrame,rawFrame,not_le.mpr him,ite_false]
  rw [hconn j t ht χ o z hz,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (raw_jump_unit _ _ _ _ z)),Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
