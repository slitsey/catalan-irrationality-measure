module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Algebra
public import CatalanCore.Carried.BranchLog

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Set Complex

namespace Data

private theorem eval_differentiable (d : Data) (p : Polynomial ℝ) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ (fun v => eval p (d.z v)) w := by
  change DifferentiableAt ℂ (fun v => (p.map (algebraMap ℝ ℂ)).eval (d.z v)) w
  exact (Polynomial.differentiable _).differentiableAt.comp w (differentiableAt_projection d.ξ d.η hw)

theorem realRoots_differentiable (d : Data) (hη : 0 < d.η) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ d.realRoots w := by
  unfold realRoots
  induction d.roots with
  | nil => simp only [List.map_nil, List.prod_nil]; fun_prop
  | cons r roots ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (differentiableAt_realRoot d.ξ hη r hw).mul ih

theorem piValue_differentiable (d : Data) (hη : 0 < d.η) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ d.piValue w := by
  change DifferentiableAt ℂ (fun v => eval d.P (d.z v) * Complex.sqrt (d.z v - 1) *
    Complex.sqrt (d.z v - d.e)) w
  exact ((eval_differentiable d d.P hw).mul (by simpa only [z, Complex.ofReal_one] using differentiableAt_realRoot d.ξ hη 1 hw)).mul
    (differentiableAt_realRoot d.ξ hη d.e hw)

theorem y_differentiable (d : Data) (hη : 0 < d.η) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ d.y w := by
  unfold y
  have hH := eval_differentiable d d.H hw
  have hr := differentiableAt_tipRoot d.η hw
  have hroots := d.realRoots_differentiable hη hw
  fun_prop

theorem phaseExp_differentiable (d : Data) (h : d.Admissible) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ d.phaseExp w := by
  unfold phaseExp
  exact ((eval_differentiable d d.N hw).add (d.y_differentiable h.η_pos hw)).div
    (d.piValue_differentiable h.η_pos hw) (d.piValue_ne_zero h.η_pos hw)

/-- The normalized marked phase exists on the entire upper cover and is odd. -/
theorem exists_phase (d : Data) (h : d.Admissible) :
    ∃ Θ : ℂ → ℂ, DifferentiableOn ℂ Θ upper ∧
      (∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) ∧ Θ I = 0 ∧
      ∀ w ∈ upper, Θ (deck w) = -Θ w := by
  have hd : DifferentiableOn ℂ d.phaseExp upper :=
    fun w hw => (d.phaseExp_differentiable h hw).differentiableWithinAt
  have hn : (0 : ℂ) ∉ d.phaseExp '' upper := by
    rintro ⟨w, hw, hz⟩
    exact d.phaseExp_ne_zero h hw hz
  obtain ⟨L, hL, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp upper_simplyConnected upper_open hd hn
  let Θ : ℂ → ℂ := fun w => L w - L I
  have hΘ : DifferentiableOn ℂ Θ upper := hL.sub_const _
  have hzero : Θ I = 0 := sub_self _
  have hI : Complex.exp (L I) = 1 := (hLeq I_mem_upper).trans (d.phaseExp_I h)
  have hExp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w := by
    intro w hw
    dsimp only [Θ]
    rw [Complex.exp_sub, show Complex.exp (L w) = d.phaseExp w from hLeq hw, hI, div_one]
  refine ⟨Θ, hΘ, hExp, hzero, ?_⟩
  have hdeck : ContinuousOn deck upper := fun w hw => (differentiableAt_deck hw).continuousAt.continuousWithinAt
  have hleft : ContinuousOn (fun w => Θ (deck w)) upper :=
    hΘ.continuousOn.comp hdeck (fun w hw => deck_mem_upper hw)
  have hright : ContinuousOn (fun w => -Θ w) upper := hΘ.continuousOn.neg
  have heq : EqOn (Complex.exp ∘ (fun w => Θ (deck w))) (Complex.exp ∘ (fun w => -Θ w)) upper := by
    intro w hw
    simp only [Function.comp_apply, hExp (deck w) (deck_mem_upper hw),
      d.phaseExp_deck h hw, Complex.exp_neg, hExp w hw]
  exact hleft.eqOn_of_eqOn_exp_comp hright upper_convex.isPreconnected heq I_mem_upper
    (by simp only [deck_I, hzero, neg_zero])

end Data

#print axioms Data.piValue_differentiable
#print axioms Data.y_differentiable
#print axioms Data.phaseExp_differentiable
#print axioms Data.exists_phase

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux


