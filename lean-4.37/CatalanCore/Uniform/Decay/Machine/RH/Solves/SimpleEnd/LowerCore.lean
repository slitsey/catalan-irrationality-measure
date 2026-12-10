module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerPhase

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem abs_arg_star (z : ℂ) : |(star z).arg| = |z.arg| := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [abs_arg_arccos (by simpa using hz),abs_arg_arccos hz]
    simp [Complex.star_def]

theorem marked_star {P : Parameters} (C : Curve P) {z : ℂ} (hz : z ∈ marked C) : star z ∈ marked C := by
  simp only [marked,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [marked]

def lowerSector (k : Fin 6) (lens : Bool) : Fin 4 :=
  if bandRight k then if lens then 2 else 0 else if lens then 3 else 1

def scaledLowerOpeningCore (D : Lenses) (k : Fin 6) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : Mat2 := by
  classical
  exact if airyOpening D k (star z) then scaledCore (lowerSector k true) j (f z)
    else scaledCore (lowerSector k false) j (f z)

theorem EndDisc.lower_core_limit {P : Parameters} {C : Curve P} {k : Fin 6}
    (hP : Admissible P) {E : EndpointPhases C k} (B : EndDisc E)
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ K : Set ℂ, IsCompact K →
      K ⊆ ball (endpointCentre C k : ℂ) r \ marked C →
      TendstoUniformlyOn (scaledLowerOpeningCore D k E.f) (fun z => modelCore (E.f z))
        atTop {z ∈ K | z.im < 0} := by
  classical
  obtain ⟨r,hr,hrB,hmargins⟩ := B.upper_sector_margins hP hD
  refine ⟨r,hr,hrB,?_⟩
  intro K hK hKU
  let Ks := star '' K
  have hKs : IsCompact Ks := hK.image continuous_star
  have hKsU : Ks ⊆ ball (endpointCentre C k : ℂ) r \ marked C := by
    rintro z ⟨w,hw,rfl⟩
    refine ⟨(B.shrink r hr hrB).phaseDisc.star_mem (hKU hw).1,?_⟩
    intro hm
    exact (hKU hw).2 (by simpa only [star_star] using marked_star C hm)
  obtain ⟨θ,hθ,hplain,hlens⟩ := hmargins Ks hKs hKsU
  have hf : ContinuousOn E.f K := fun z hz =>
    (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_analytic.continuousAt.continuousWithinAt
  have heM : (endpointCentre C k : ℂ) ∈ marked C := by fin_cases k <;> simp [endpointCentre,marked]
  have hf0 : ∀ z ∈ K, E.f z ≠ 0 := by
    intro z hz
    apply (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_nonzero
    intro he
    exact (hKU hz).2 (he.symm ▸ heM)
  let A := {z ∈ K | z.im < 0 ∧ ¬airyOpening D k (star z)}
  let L := {z ∈ K | z.im < 0 ∧ airyOpening D k (star z)}
  have href (z : ℂ) (hz : z ∈ K) : |(E.f (star z)).arg| = |(E.f z).arg| := by
    rw [(B.phases z (ball_subset_ball hrB (hKU hz).1)).f_reflect,abs_arg_star]
  have hArgA : ∀ z ∈ A, E.f z ∈ airySector θ (lowerSector k false) := by
    intro z hz
    have hh := B.phaseDisc.lower_side (ball_subset_ball hrB (hKU hz.1).1) hz.2.1
    have ha := hplain (star z) ⟨z,hz.1,rfl⟩ (by simpa using neg_pos.mpr hz.2.1) hz.2.2
    rw [href z hz.1] at ha
    cases hright : bandRight k
    · simpa [lowerSector,hright] using sector_of_abs_angle (by simpa [hright] using hh) ha
    · simpa [lowerSector,hright] using upper_sector_of_abs_angle (by simpa [hright] using hh) ha
  have hArgL : ∀ z ∈ L, E.f z ∈ airySector θ (lowerSector k true) := by
    intro z hz
    have hh := B.phaseDisc.lower_side (ball_subset_ball hrB (hKU hz.1).1) hz.2.1
    have ha := hlens (star z) ⟨z,hz.1,rfl⟩ (by simpa using neg_pos.mpr hz.2.1) hz.2.2
    rw [href z hz.1] at ha
    cases hright : bandRight k
    · simpa [lowerSector,hright] using lens_sector_of_abs_angle (by simpa [hright] using hh) ha
    · simpa [lowerSector,hright] using upper_lens_sector_of_abs_angle (by simpa [hright] using hh) ha
  have hA := scaledCore_uniform_limit_subset hK (show A ⊆ K from fun _ hz => hz.1) hf hf0
    (lowerSector k false) hθ hArgA
  have hL := scaledCore_uniform_limit_subset hK (show L ⊆ K from fun _ hz => hz.1) hf hf0
    (lowerSector k true) hθ hArgL
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA ε hε,
    Metric.tendstoUniformlyOn_iff.mp hL ε hε] with j hjA hjL z hz
  by_cases ho : airyOpening D k (star z)
  · simpa only [scaledLowerOpeningCore,ho,ite_true,modelCore] using hjL z ⟨hz.1,hz.2,ho⟩
  · simpa only [scaledLowerOpeningCore,ho,ite_false,modelCore] using hjA z ⟨hz.1,hz.2,ho⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
