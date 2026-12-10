module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelWeights
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelTransitions
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ChartDomain
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelHolomorphic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The limiting model has the fixed physical sheet continuation on either adjacent interval. -/
theorem physicalModel_weight_germ (P : Parameters) (o : Offset P) (parity : Fin 2)
    {κ : ℂ} (hκ : ‖κ‖ = 1) (t : ℂ) (left : Bool) {x : ℝ}
    (hx : if left then x < -1 else -1 < x ∧ x < 0)
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (x : ℂ)) (hH0 : H x ≠ 0) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → physicalModel (offset P o) (sign P o parity) κ H z = G z) ∧
      (z.im < 0 → physicalModel (offset P o) (sign P o parity) κ H z *
        monomial (weights P o parity κ t) (if left then 1 else 2) z = G z) := by
  have hsign : sign P o parity ≠ 0 := by
    dsimp [sign]
    exact zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)
  have hk : κ ≠ 0 := by intro he; simp [he] at hκ
  obtain ⟨G, hG, hGu, hfaces⟩ := physicalModel_boundary_germ (offset P o) hsign hk left hx hH hH0
  have hx0 : x < 0 := by cases left; exact hx.2; exact lt_trans hx (by norm_num)
  have hxc0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_lt hx0)
  have hxc1 : (x : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt (lt_trans hx0 zero_lt_one))
  have hR := rootCoefficient_analyticAt_real hx0
  have hR0 := rootCoefficient_ne_of_ne_one hxc1
  obtain ⟨hW, hW0⟩ := contourPhaseRoot_germ left hx hH hH0
  refine ⟨G, hG, ?_⟩
  filter_upwards [hfaces, hR.continuousAt.eventually_ne hR0,
    hW.continuousAt.eventually_ne hW0, continuousAt_id.eventually_ne hxc0,
    continuousAt_id.eventually_ne hxc1] with z hface hRz hWz hz0 hz1
  change z ≠ 0 at hz0
  change z ≠ 1 at hz1
  refine ⟨hface.1, ?_⟩
  intro him
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    rw [← modelJump_gap_weights P o parity κ t (contourPhaseRoot false H z)
      (rowCoefficient (offset P o) H rootCoefficient z) hz0 hz1]
    exact hface.2 him
  · simp only [ite_true]
    rw [← modelJump_band_weights P o parity κ t him hWz hRz]
    exact hface.2 him

theorem CurveData.model_jump {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {κ : ℂ} (hκ : ‖κ‖ = 1) (t : ℂ) (o : Offset P) (parity : Fin 2)
    {I : Fin 9} {x : ℝ} (hx : x ∈ C.interval I) (hxd : (x : ℂ) ∈ X.domain) (r a : Fin 4) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → physicalModel (offset P o) (sign P o parity) κ X.H z r a = F z) ∧
      (z.im < 0 → physicalModel (offset P o) (sign P o parity) κ X.H z r (Ends.sheet I a) *
        weights P o parity κ t I a z = F z) := by
  have hH := (X.analytic (x : ℂ) (X.domain_subset hxd)).2.1
  have hH0 := X.coefficient_ne (x : ℂ) (X.domain_subset hxd)
  have hg : ∃ G : ℂ → Mat, AnalyticAt ℂ G (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → physicalModel (offset P o) (sign P o parity) κ X.H z = G z) ∧
      (z.im < 0 → physicalModel (offset P o) (sign P o parity) κ X.H z *
        monomial (weights P o parity κ t) I z = G z) := by
    rcases X.domain_intervals hx hxd with hI | hI
    · subst I
      exact physicalModel_weight_germ P o parity hκ t true hx.2 hH hH0
    · subst I
      exact physicalModel_weight_germ P o parity hκ t false
        ⟨hx.1, lt_trans hx.2 C.order.2.2.1⟩ hH hH0
  obtain ⟨G, hG, hfaces⟩ := hg
  refine ⟨fun z => G z r a, analyticAt_matrix_entry hG r a, ?_⟩
  filter_upwards [hfaces] with z hz
  constructor
  · intro him; exact congrArg (fun M : Mat => M r a) (hz.1 him)
  · intro him
    have hh := congrArg (fun M : Mat => M r a) (hz.2 him)
    simpa only [mul_monomial] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
