module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelTransitions
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem real_not_mem {U : Set ℂ} (hU : U ⊆ {z : ℂ | z.im ≠ 0}) (x : ℝ) : (x : ℂ) ∉ U := by
  intro hx; exact hU hx (by simp)

/-- Away from the real axis, exact analytic normalization supplies a complete local chart. -/
noncomputable def local_nonreal_limit {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (U : Set ℂ) (hU : IsOpen U) (hUnr : U ⊆ {z : ℂ | z.im ≠ 0}) (hUi : U ∉ cobounded ℂ)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat)
    (hFu : ∀ j t k o z, z ∈ U → IsUnit (F j t k o z))
    (hFh : ∀ j t k o, DifferentiableOn ℂ (F j t k o) U)
    (hlim : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖normalizedFrame P C D F j t k o z-1‖ ≤ ε)
    (hinv : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖(normalizedFrame P C D F j t k o z)⁻¹-1‖ ≤ ε) :
    Local P C δ D U where
  open_set := hU
  F := F
  M := fun _ _ _ _ _ => 1
  start := 0
  unit := fun j _ t _ k _ o z hz _ => hFu j t k o z hz
  holomorphic := fun j _ t _ k _ o => (hFh j t k o).mono (fun _ hz => hz.1)
  exact := by
    intro j _ t _ k _ V hV hVU o v hv
    refine ⟨fun z => v z ᵥ* (F j t k o z)⁻¹, ?_, fun _ _ _ => rfl⟩
    intro z hz
    have hvh : DifferentiableOn ℂ v V := hv.holo.mono (fun w hw => ⟨hw, hUnr (hVU hw)⟩)
    have hvA := hvh.analyticAt (hV.mem_nhds hz)
    have hFA := (hFh j t k o).analyticAt (hU.mem_nhds (hVU hz))
    apply DifferentiableAt.differentiableWithinAt
    apply AnalyticAt.differentiableAt
    apply analyticAt_pi_iff.mpr
    intro a
    change AnalyticAt ℂ (fun z => ∑ r : Fin 4, v z r * (F j t k o z)⁻¹ r a) z
    apply Finset.analyticAt_fun_sum
    intro r _
    exact (analyticAt_pi_iff.mp hvA r).mul
      (analyticAt_matrix_entry (analyticAt_matrix_inv hFA (hFu j t k o z (hVU hz))) r a)
  converse := by
    intro j _ t _ k _ V hV hVU o h hh
    constructor
    · intro z hz
      have hha := hh.analyticAt (hV.mem_nhds hz.1)
      have hFa := (hFh j t k o).analyticAt (hU.mem_nhds (hVU hz.1))
      apply DifferentiableAt.differentiableWithinAt
      apply AnalyticAt.differentiableAt
      apply analyticAt_pi_iff.mpr
      intro a
      change AnalyticAt ℂ (fun z => ∑ r : Fin 4, h z r * F j t k o z r a) z
      exact Finset.analyticAt_fun_sum Finset.univ fun r _ =>
        (analyticAt_pi_iff.mp hha r).mul (analyticAt_matrix_entry hFa r a)
    · intro x hx; exact False.elim (real_not_mem hUnr x (hVU hx))
    · intro hx; exact False.elim (real_not_mem hUnr 0 (hVU hx))
    · intro hx; exact False.elim (real_not_mem hUnr 1 (hVU hx))
    · intro hx; exact False.elim (real_not_mem hUnr (-1) (by simpa using hVU hx))
  marked_bound := by
    constructor
    · intro p hp; exact False.elim (real_not_mem hUnr p.val hp)
    · intro h; exact False.elim (hUi h)
  model_unit := by intros; exact isUnit_one
  model_holo := by intros; exact differentiableOn_const _
  model_type := by
    intro κ t hκ ht o parity r
    constructor
    · intro a; exact differentiableOn_const _
    · intro I x _ hx; exact False.elim (real_not_mem hUnr x hx)
    · intro p _ hp; exact False.elim (real_not_mem hUnr p.1 hp)
    · intro hp; exact False.elim (real_not_mem hUnr 0 hp)
    · intro h; exact False.elim (hUi h)
  model_bounded := by
    intro K _ _
    refine ⟨1, zero_lt_one, ?_⟩
    intros; simp
  model_continuous := by
    intro K _ _ κ t _ _ ε hε
    exact Eventually.of_forall (fun _ _ _ _ _ _ => by simpa using hε.le)
  normalization := by intro h; exact False.elim (hUi h)
  model_normalization := by intro h; exact False.elim (hUi h)
  limit := hlim
  inverse_limit := by simpa only [inv_one,normalizedFrame] using hinv

/-- Exact normalization is a special case of the off-real limiting construction. -/
noncomputable def local_nonreal {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (U : Set ℂ) (hU : IsOpen U) (hUnr : U ⊆ {z : ℂ | z.im ≠ 0}) (hUi : U ∉ cobounded ℂ)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat)
    (hFu : ∀ j t k o z, z ∈ U → IsUnit (F j t k o z))
    (hFh : ∀ j t k o, DifferentiableOn ℂ (F j t k o) U)
    (hFn : ∀ j t k o z, z ∈ U → normalizedFrame P C D F j t k o z = 1) :
    Local P C δ D U := by
  apply local_nonreal_limit C δ D U hU hUnr hUi F hFu hFh
  · intro K _ hKU ε hε
    apply Eventually.of_forall
    intro j t _ k _ o z hz _
    rw [hFn j t k o z (hKU hz).1]
    simpa using hε.le
  · intro K _ hKU ε hε
    apply Eventually.of_forall
    intro j t _ k _ o z hz _
    rw [hFn j t k o z (hKU hz).1]
    simpa using hε.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

