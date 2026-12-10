module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Subpole
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem matrix_frame_cancel {F G J V W : Mat} (hF : IsUnit F) (hG : IsUnit G)
    (hFG : F * J = G) (hVW : V * J = W) : V * F⁻¹ = W * G⁻¹ := by
  have hFi := Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det _).mp hF)
  have hGi := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hj : F⁻¹ * G = J := by rw [← hFG, ← Matrix.mul_assoc, hFi]; simp
  have hi : F⁻¹ = J * G⁻¹ := by rw [← hj, Matrix.mul_assoc, hGi]; simp
  rw [hi, ← Matrix.mul_assoc, hVW]

theorem matrix_off_real_extension {U : Set ℂ} {f : ℂ → Mat}
    (hg : ∀ x ∈ U, ∃ g : ℂ → Mat, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → f z = g z) :
    ∃ h : ℂ → Mat, DifferentiableOn ℂ h U ∧ ∀ x ∈ U, x.im ≠ 0 → h x = f x := by
  let h : ℂ → Mat := fun z r a => extendFrom {w : ℂ | w.im ≠ 0} (fun w => f w r a) z
  have ha : ∀ r a, ∀ x ∈ U, AnalyticAt ℂ (fun z => h z r a) x := by
    intro r a
    apply analytic_extend_off_real
    intro x hx
    obtain ⟨g, hga, he⟩ := hg x hx
    refine ⟨fun z => g z r a, SimpleEnd.frame_entry_analytic hga r a, ?_⟩
    filter_upwards [he] with z hz him
    exact congrArg (fun A : Mat => A r a) (hz him)
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    exact (analyticAt_matrix_of_entries (fun r a => ha r a x hx)).differentiableAt.differentiableWithinAt
  · intro x hx him
    obtain ⟨g, hga, he⟩ := hg x hx
    have he0 : f x = g x := he.self_of_nhds him
    ext r a
    apply extendFrom_eq (dense_nonreal x)
    have ht := (SimpleEnd.frame_entry_analytic hga r a).continuousAt.continuousWithinAt
      (s := {w : ℂ | w.im ≠ 0})
    rw [he0]
    apply Filter.Tendsto.congr' _ ht
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz himz
    exact (congrArg (fun A : Mat => A r a) (hz himz)).symm

/-- Ordinary germs and a subpole estimate suffice to extend a ramified principal gauge. -/
theorem subpole_matrix_germ_extension {U : Set ℂ} (hU : IsOpen U) {e : ℂ} (he : e ∈ U) (heim : e.im = 0)
    {f : ℂ → Mat}
    (hg : ∀ x ∈ U \ {e}, ∃ g : ℂ → Mat, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → f z = g z)
    (hb : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 e, z.im ≠ 0 → ‖(z - e) • f z‖ ≤ ε) :
    ∃ h : ℂ → Mat, DifferentiableOn ℂ h U ∧ ∀ z ∈ U, z.im ≠ 0 → h z = f z := by
  obtain ⟨q, hq, heq⟩ := matrix_off_real_extension hg
  have hqb : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 e, z.im ≠ 0 → ‖(z - e) • q z‖ ≤ ε := by
    intro ε hε
    filter_upwards [hb ε hε, hU.mem_nhds he] with z hz hzU him
    by_cases hze : z = e
    · simp [hze, hε.le]
    · rw [heq z ⟨hzU, hze⟩ him]
      exact hz him
  obtain ⟨h, hh, heh⟩ := subpole_off_real_extension hU he hq hqb
  refine ⟨h, hh, ?_⟩
  intro z hz him
  by_cases hze : z = e
  · subst z
    exact False.elim (him heim)
  · rw [heh z hze]
    exact heq z ⟨hz, hze⟩ him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
