module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Reflection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIdentity

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate

theorem affineLeg_deriv (a b : ℝ) (hab : a < b) (z : ℂ) :
    deriv (affineLeg a b hab).γ z = ((b-a : ℝ) : ℂ) := by
  have hd : HasDerivAt (fun z : ℂ => (a : ℂ) + ((b-a : ℝ) : ℂ)*z) ((b-a : ℝ) : ℂ) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (((b-a : ℝ) : ℂ))).const_add (a : ℂ)
  exact hd.deriv

/-- A constant imaginary real trace gives exactly the real density jump.
Only the analytic upper extension and its reflected lower extension are inputs. -/
theorem real_jump_of_extension (a b : ℝ) (hab : a < b) {t d : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {U : Set ℂ} (hU : IsOpen U)
    (hx : (affineLeg a b hab).γ (t : ℂ) ∈ U) {E G : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E U)
    (hp : ∀ z ∈ U, 0 < z.im → G z = E z - (Real.pi : ℂ)*I)
    (hm : ∀ z, conj z ∈ U → z.im < 0 → G z = conjugateFunction E z + (Real.pi : ℂ)*I)
    (htrace : ∀ x ∈ Ioo a b, (x : ℂ) ∈ U → (E (x : ℂ)).im = Real.pi*(1-d)) :
    GJump (affineLeg a b hab) (fun _ => (((b-a)*d : ℝ) : ℂ)) G t := by
  let L := affineLeg a b hab
  have hγ : Continuous L.γ := by dsimp [L, affineLeg]; fun_prop
  have hxreal : conj (L.γ (t : ℂ)) = L.γ (t : ℂ) := by simp [L, affineLeg]
  let O := L.γ ⁻¹' (U ∩ conj ⁻¹' U)
  have hO : IsOpen O := hγ.isOpen_preimage _ (hU.inter (hU.preimage Complex.continuous_conj))
  have htO : (t : ℂ) ∈ O := ⟨hx, by change conj (L.γ (t : ℂ)) ∈ U; rw [hxreal]; exact hx⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hO (t : ℂ) htO
  let V := ball (t : ℂ) r
  have hV : IsOpen V := isOpen_ball
  have htV : (t : ℂ) ∈ V := mem_ball_self hr
  have himage : L.γ '' V ⊆ U := by rintro z ⟨τ,hτ,rfl⟩; exact (hball hτ).1
  have hconjimage : L.γ '' V ⊆ conj ⁻¹' U := by rintro z ⟨τ,hτ,rfl⟩; exact (hball hτ).2
  let Gp : ℂ → ℂ := fun z => E z - (Real.pi : ℂ)*I
  let Gm : ℂ → ℂ := fun z => conjugateFunction E z + (Real.pi : ℂ)*I
  have hGp : DifferentiableOn ℂ Gp (L.γ '' V) := (hE.mono himage).sub_const _
  have hGm : DifferentiableOn ℂ Gm (L.γ '' V) :=
    ((conjugateFunction_differentiableOn hU hE).mono hconjimage).add_const _
  have hspan : ((b-a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.ne'
  have hder : ∀ τ ∈ V, deriv L.γ τ ≠ 0 := by intro τ _; exact (affineLeg_deriv a b hab τ) ▸ hspan
  have him (τ : ℂ) : (L.γ τ).im = (b-a)*τ.im := by simp [L,affineLeg]
  refine ⟨V,hV,htV,(by intro τ _; trivial),hder,Gp,Gm,hGp,hGm,?_,?_,?_⟩
  · intro τ hτ hi
    exact hp _ (himage ⟨τ,hτ,rfl⟩) (by rw [him]; exact mul_pos (sub_pos.mpr hab) hi)
  · intro τ hτ hi
    exact hm _ (hconjimage ⟨τ,hτ,rfl⟩) (by rw [him]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) hi)
  · have hopen := image_open_of_deriv hV (by intro τ _; trivial) hder
    have hf : AnalyticOnNhd ℂ (fun τ => Gp (L.γ τ) - Gm (L.γ τ)) V :=
      ((hGp.analyticOnNhd hopen).comp (L.analyticOnNhd.mono (by intro τ _; trivial)) (by intro τ hτ; exact ⟨τ,hτ,rfl⟩)).sub
        ((hGm.analyticOnNhd hopen).comp (L.analyticOnNhd.mono (by intro τ _; trivial)) (by intro τ hτ; exact ⟨τ,hτ,rfl⟩))
    have heq := analytic_eq_on_real_interval hV (convex_ball _ _).isPreconnected hf
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => -(2*(Real.pi : ℂ)*I)*(d : ℂ)) V) ht htV (by
        intro s hs hsV
        have hsab : a+(b-a)*s ∈ Ioo a b := by constructor <;> nlinarith [hs.1,hs.2]
        have he : ((a+(b-a)*s : ℝ) : ℂ) = L.γ (s : ℂ) := by simp [L,affineLeg,ofReal_add,ofReal_mul,ofReal_sub]
        have htr := htrace _ hsab (by rw [he]; exact himage ⟨s,hsV,rfl⟩)
        rw [he] at htr
        have hreal : conj (L.γ (s : ℂ)) = L.γ (s : ℂ) := by simp [L,affineLeg]
        dsimp [Gp,Gm,conjugateFunction]
        simp only [Function.comp_def,hreal]
        apply Complex.ext <;> simp [mul_re,mul_im] <;> nlinarith)
    intro τ hτ
    have hval : Gp ((affineLeg a b hab).γ τ) - Gm ((affineLeg a b hab).γ τ) = -(2*(Real.pi : ℂ)*I)*(d : ℂ) := heq hτ
    rw [hval, affineLeg_deriv a b hab τ]
    push_cast
    rw [ofReal_sub] at hspan
    field_simp [hspan]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.real_jump_of_extension
