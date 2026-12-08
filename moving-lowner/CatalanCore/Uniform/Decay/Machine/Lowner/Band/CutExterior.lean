module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.DensityCoefficients

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem densityCuts_nonempty (d : Data) (J : ℝ) : (densityCuts d J).Nonempty := by
  classical
  exact ⟨0,by simp [densityCuts]⟩

noncomputable def densityCutMax (d : Data) (J : ℝ) : ℝ :=
  (densityCuts d J).max' (densityCuts_nonempty d J)

noncomputable def densityCutMin (d : Data) (J : ℝ) : ℝ :=
  (densityCuts d J).min' (densityCuts_nonempty d J)

theorem densityCut_le_max (d : Data) (J : ℝ) {q : ℝ} (hq : q ∈ densityCuts d J) :
    q ≤ densityCutMax d J := Finset.le_max' _ q hq

theorem densityCut_min_le (d : Data) (J : ℝ) {q : ℝ} (hq : q ∈ densityCuts d J) :
    densityCutMin d J ≤ q := Finset.min'_le _ q hq

theorem baseUncharged_of_not_mem_densityCuts (d : Data) (h : d.Admissible) (J x : ℝ)
    (hx : x ∉ densityCuts d J) : x ∈ baseUncharged d := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro hp
    have hpr : d.P.eval x = 0 := by rw [eval_real] at hp; exact_mod_cast hp
    have hr := (Polynomial.mem_roots (P_polynomial_ne_zero d h)).mpr hpr
    exact hx (by simp [densityCuts,hr])
  · intro hh
    exact hx (by simp [densityCuts,hh])
  · intro hh
    exact hx (by simp [densityCuts,hh])

theorem eventually_baseUncharged (d : Data) (h : d.Admissible) :
    (∀ᶠ x in (atBot : Filter ℝ), x ∈ baseUncharged d) ∧
      (∀ᶠ x in (atTop : Filter ℝ), x ∈ baseUncharged d) := by
  classical
  have hl : ∀ᶠ x in (atBot : Filter ℝ), ∀ q ∈ densityCuts d 0, x < q :=
    (eventually_all_finset _).mpr (fun q _ => eventually_lt_atBot q)
  have hr : ∀ᶠ x in (atTop : Filter ℝ), ∀ q ∈ densityCuts d 0, q < x :=
    (eventually_all_finset _).mpr (fun q _ => eventually_gt_atTop q)
  constructor
  · filter_upwards [hl] with x hx
    exact baseUncharged_of_not_mem_densityCuts d h 0 x (fun hh => lt_irrefl _ (hx x hh))
  · filter_upwards [hr] with x hx
    exact baseUncharged_of_not_mem_densityCuts d h 0 x (fun hh => lt_irrefl _ (hx x hh))

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
