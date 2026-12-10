module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CbSectors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpeningSectors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.NormalizedCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def airyOpening (D : Lenses) (k : Fin 6) (z : ℂ) : Prop :=
  if k = 1 then z ∉ D.left else z ∈ bandOpening D k

def upperSector (k : Fin 6) (lens : Bool) : Fin 4 :=
  if bandRight k then if lens then 3 else 1 else if lens then 2 else 0

def scaledOpeningCore (D : Lenses) (k : Fin 6) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : Mat2 := by
  classical
  exact if airyOpening D k z then scaledCore (upperSector k true) j (f z)
    else scaledCore (upperSector k false) j (f z)

theorem EndDisc.upper_sector_margins {P : Parameters} {C : Curve P} {k : Fin 6}
    (hP : Admissible P) {E : EndpointPhases C k} (B : EndDisc E)
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ K : Set ℂ, IsCompact K →
      K ⊆ ball (endpointCentre C k : ℂ) r \ marked C →
      ∃ θ ∈ Ioo (0 : ℝ) (Real.pi/2),
        (∀ z ∈ K, 0 < z.im → ¬airyOpening D k z → |(E.f z).arg| ≤ Real.pi-θ) ∧
        (∀ z ∈ K, 0 < z.im → airyOpening D k z → Real.pi/3+θ ≤ |(E.f z).arg|) := by
  classical
  by_cases hk : k = 1
  · subst k
    simpa [airyOpening,endpointCentre] using B.cb_sector_margins hP hD
  · simpa only [airyOpening,hk,ite_false] using B.opening_sector_margins hP hD hk

theorem EndDisc.upper_core_limit {P : Parameters} {C : Curve P} {k : Fin 6}
    (hP : Admissible P) {E : EndpointPhases C k} (B : EndDisc E)
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ K : Set ℂ, IsCompact K →
      K ⊆ ball (endpointCentre C k : ℂ) r \ marked C →
      TendstoUniformlyOn (scaledOpeningCore D k E.f) (fun z => modelCore (E.f z))
        atTop {z ∈ K | 0 < z.im} := by
  classical
  obtain ⟨r,hr,hrB,hmargins⟩ := B.upper_sector_margins hP hD
  refine ⟨r,hr,hrB,?_⟩
  intro K hK hKU
  obtain ⟨θ,hθ,hplain,hlens⟩ := hmargins K hK hKU
  have hf : ContinuousOn E.f K := fun z hz =>
    (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_analytic.continuousAt.continuousWithinAt
  have heM : (endpointCentre C k : ℂ) ∈ marked C := by fin_cases k <;> simp [endpointCentre,marked]
  have hf0 : ∀ z ∈ K, E.f z ≠ 0 := by
    intro z hz
    apply (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_nonzero
    intro he
    exact (hKU hz).2 (he.symm ▸ heM)
  let A := {z ∈ K | 0 < z.im ∧ ¬airyOpening D k z}
  let L := {z ∈ K | 0 < z.im ∧ airyOpening D k z}
  have hArgA : ∀ z ∈ A, E.f z ∈ airySector θ (upperSector k false) := by
    intro z hz
    have hh := (B.phases z (ball_subset_ball hrB (hKU hz.1).1)).f_side hz.2.1
    have ha := hplain z hz.1 hz.2.1 hz.2.2
    cases hright : bandRight k
    · simpa [upperSector,hright] using upper_sector_of_abs_angle (by simpa [hright] using hh) ha
    · simpa [upperSector,hright] using sector_of_abs_angle (by simpa [hright] using hh) ha
  have hArgL : ∀ z ∈ L, E.f z ∈ airySector θ (upperSector k true) := by
    intro z hz
    have hh := (B.phases z (ball_subset_ball hrB (hKU hz.1).1)).f_side hz.2.1
    have ha := hlens z hz.1 hz.2.1 hz.2.2
    cases hright : bandRight k
    · simpa [upperSector,hright] using upper_lens_sector_of_abs_angle (by simpa [hright] using hh) ha
    · simpa [upperSector,hright] using lens_sector_of_abs_angle (by simpa [hright] using hh) ha
  have hA := scaledCore_uniform_limit_subset hK (show A ⊆ K from fun _ hz => hz.1) hf hf0
    (upperSector k false) hθ hArgA
  have hL := scaledCore_uniform_limit_subset hK (show L ⊆ K from fun _ hz => hz.1) hf hf0
    (upperSector k true) hθ hArgL
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA ε hε,
    Metric.tendstoUniformlyOn_iff.mp hL ε hε] with j hjA hjL z hz
  by_cases ho : airyOpening D k z
  · simpa only [scaledOpeningCore,ho,ite_true,modelCore] using hjL z ⟨hz.1,hz.2,ho⟩
  · simpa only [scaledOpeningCore,ho,ite_false,modelCore] using hjA z ⟨hz.1,hz.2,ho⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

