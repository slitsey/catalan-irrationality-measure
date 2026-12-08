module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.IVT
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Bounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Set Filter MeasureTheory SolveAux SolveAux.Period
open scoped Topology

/-- Residual control yields a constant dominator without separate pole/root bounds. -/
theorem quotient_integral_continuous {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    (K D R v : T → ℝ → ℂ) (M δ : ℝ) (hδ : δ < 1)
    (hmeas : ∀ x,AEStronglyMeasurable (fun t => K x t/(D x t*R x t))
      (volume.restrict (Ioo (0:ℝ) 1)))
    (hres : ∀ x,∀ t ∈ Ioo (0:ℝ) 1,‖1-(v x t*D x t*R x t)^2‖ ≤ δ)
    (hM : ∀ x,∀ t ∈ Ioo (0:ℝ) 1,‖K x t*v x t‖ ≤ M)
    (hK : ∀ t ∈ Ioo (0:ℝ) 1,Continuous (fun x => K x t))
    (hD : ∀ t ∈ Ioo (0:ℝ) 1,Continuous (fun x => D x t))
    (hR : ∀ t ∈ Ioo (0:ℝ) 1,Continuous (fun x => R x t)) :
    Continuous (fun x => ∫ t in Ioo (0:ℝ) 1,K x t/(D x t*R x t)) := by
  apply integral_continuous _ (M/(1-δ)) hmeas
  · intro x t ht
    exact (norm_div_le_of_square_residual _ _ _ _ δ hδ (hres x t ht)).trans
      (div_le_div_of_nonneg_right (hM x t ht) (sub_nonneg.mpr hδ.le))
  · intro t ht
    apply (hK t ht).div ((hD t ht).mul (hR t ht))
    intro x he
    change D x t*R x t=0 at he
    have h := norm_lower_of_square_residual _ δ hδ (hres x t ht)
    have he' : v x t*D x t*R x t=0 := by rw [mul_assoc,he,mul_zero]
    rw [he',norm_zero] at h
    linarith

/-- Dominated convergence supplies the analytic input to the algebraic IVT. -/
theorem check_integral_sound {n : ℕ} (equations : Fin n → Scalar (n+1))
    (F : (Fin (n+1) → ℝ) → ℝ → ℂ) (C : Certificate n) (M : ℝ)
    (hmeas : ∀ x,InBox (Fin.cons C.tlo C.wide.lo) (Fin.cons C.thi C.wide.hi) x →
      AEStronglyMeasurable (F x) (volume.restrict (Ioo (0:ℝ) 1)))
    (hbound : ∀ x,InBox (Fin.cons C.tlo C.wide.lo) (Fin.cons C.thi C.wide.hi) x →
      ∀ s ∈ Ioo (0:ℝ) 1,‖F x s‖ ≤ M)
    (hpoint : ∀ s ∈ Ioo (0:ℝ) 1,ContinuousOn (fun x => F x s)
      {x | InBox (Fin.cons C.tlo C.wide.lo) (Fin.cons C.thi C.wide.hi) x})
    (hleft : ∀ y,InBox C.left.lo C.left.hi y → C.leftValue.Contains
      ((∫ s in Ioo (0:ℝ) 1,F (Fin.cons (C.tlo:ℝ) y) s).re))
    (hright : ∀ y,InBox C.right.lo C.right.hi y → C.rightValue.Contains
      ((∫ s in Ioo (0:ℝ) 1,F (Fin.cons (C.thi:ℝ) y) s).re))
    (hcheck : C.check equations=true) :
    ∃ t y, t ∈ Icc (C.tlo:ℝ) C.thi ∧ InBox C.wide.lo C.wide.hi y ∧
      (∀ i,(equations i).eval (Fin.cons t y)=0) ∧
      (∫ s in Ioo (0:ℝ) 1,F (Fin.cons t y) s).re=0 := by
  have hc : ∀ (g : Icc (C.tlo:ℝ) C.thi → (Fin n → ℝ)),Continuous g →
      (∀ t,InBox C.wide.lo C.wide.hi (g t)) →
      Continuous (fun t => (∫ s in Ioo (0:ℝ) 1,F (Fin.cons t.val (g t)) s).re) := by
    intro g hg hb
    have hp : Continuous (fun t : Icc (C.tlo:ℝ) C.thi => (Fin.cons t.val (g t) : Fin (n+1) → ℝ)) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_subtype_val
      · exact (continuous_apply j).comp hg
    have hx := fun t => pack_inBox C.tlo C.thi C.wide.lo C.wide.hi t.property (hb t)
    apply Complex.continuous_re.comp
    apply integral_continuous _ M
    · intro t
      exact hmeas _ (hx t)
    · intro t s hs
      exact hbound _ (hx t) s hs
    · intro s hs
      exact (hpoint s hs).comp_continuous hp hx
  obtain ⟨g,hg,hfamily,t,ht⟩ := check_sound equations (fun x => (∫ s in Ioo (0:ℝ) 1,F x s).re) C (fun g hg hb _ => hc g hg hb)
      (fun y hy _ => hleft y hy) (fun y hy _ => hright y hy) hcheck
  refine ⟨t.val,g t,t.property,(hfamily t).1,?_,ht⟩
  exact ((hfamily t).2 (g t) (hfamily t).1).mpr rfl

#print axioms quotient_integral_continuous
#print axioms check_integral_sound
end CatalanCore.Uniform.Decay.Machine.Direct
