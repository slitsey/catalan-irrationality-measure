module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.UpperGermNeighborhood
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealJump

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open scoped ComplexConjugate

noncomputable def reflectedField (P : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then P z-(Real.pi : ℂ)*I else conjugateFunction P z+(Real.pi : ℂ)*I

theorem reflectedField_upper (P : ℂ → ℂ) {z : ℂ} (hz : 0 ≤ z.im) :
    reflectedField P z = P z-(Real.pi : ℂ)*I := by simp only [reflectedField,if_pos hz]

theorem reflectedField_lower (P : ℂ → ℂ) {z : ℂ} (hz : z.im < 0) :
    reflectedField P z = conjugateFunction P z+(Real.pi : ℂ)*I := by simp only [reflectedField,if_neg (not_le.mpr hz)]

theorem reflectedField_differentiableAt_upper {P : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (hP : DifferentiableAt ℂ P z) : DifferentiableAt ℂ (reflectedField P) z := by
  apply (hP.sub_const _).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  exact reflectedField_upper P hw.le

theorem reflectedField_differentiableAt_lower {P : ℂ → ℂ} {z : ℂ} (hz : z.im < 0)
    (hP : DifferentiableAt ℂ P (conj z)) : DifferentiableAt ℂ (reflectedField P) z := by
  have hp : DifferentiableAt ℂ (conjugateFunction P) z := by simpa only [conjugateFunction,Complex.conj_conj] using hP.conj_conj
  apply (hp.add_const _).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz] with w hw
  exact reflectedField_lower P hw

/-- The phase boundary germs give the actual reflected-field real-axis jump. -/
theorem reflectedField_real_jump (a b : ℝ) (hab : a < b) {t d : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {P E : ℂ → ℂ}
    (hE : AnalyticAt ℂ E (((a+(b-a)*t : ℝ) : ℂ)))
    (heq : E =ᶠ[𝓝[upper] (((a+(b-a)*t : ℝ) : ℂ))] P)
    (hP : ∀ r ∈ Ioo a b, ContinuousWithinAt P upper (r : ℂ))
    (hIm : ∀ r ∈ Ioo a b, (P (r : ℂ)).im = Real.pi*(1-d)) :
    GJump (affineLeg a b hab) (fun _ => (((b-a)*d : ℝ) : ℂ)) (reflectedField P) t := by
  have hx : a+(b-a)*t ∈ Ioo a b := by constructor <;> nlinarith [ht.1,ht.2]
  obtain ⟨U,hU,hxU,hEU,hagree⟩ := upper_germ_neighborhood hx hE heq hP
  apply real_jump_of_extension a b hab ht hU (by simpa [affineLeg,ofReal_add,ofReal_mul,ofReal_sub] using hxU) hEU
  · intro z hz hi
    rw [reflectedField_upper P hi.le,hagree z hz hi.le]
  · intro z hz hi
    rw [reflectedField_lower P hi]
    dsimp [conjugateFunction]
    rw [hagree (conj z) hz (by change 0 ≤ -z.im; linarith)]
  · intro r hr hrU
    rw [← hagree (r : ℂ) hrU (by simp)]
    exact hIm r hr

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedField_real_jump
