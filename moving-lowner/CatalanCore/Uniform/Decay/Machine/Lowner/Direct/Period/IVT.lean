module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Certificate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux SolveAux.Period
open Set Filter MeasureTheory
open scoped Topology

/-- Dominated convergence on the open integration interval. -/
theorem integral_continuous {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T]
    (F : T → ℝ → ℂ) (M : ℝ)
    (hmeas : ∀ x,AEStronglyMeasurable (F x) (volume.restrict (Ioo (0:ℝ) 1)))
    (hbound : ∀ x,∀ t ∈ Ioo (0:ℝ) 1,‖F x t‖ ≤ M)
    (hcont : ∀ t ∈ Ioo (0:ℝ) 1,Continuous (fun x => F x t)) :
    Continuous (fun x => ∫ t in Ioo (0:ℝ) 1,F x t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply MeasureTheory.continuousAt_of_dominated (bound := fun _ : ℝ => M)
  · exact Filter.Eventually.of_forall hmeas
  · exact Filter.Eventually.of_forall (fun u => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hbound u t ht)
  · exact integrableOn_const (hs := by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hcont t ht).continuousAt

/-- The principal root is continuous along any factor path off the real cut. -/
theorem sqrt_continuousAt_of_im_ne_zero {T : Type*} [TopologicalSpace T]
    (z : T → ℂ) (x : T) (hz : ContinuousAt z x) (him : (z x).im ≠ 0) :
    ContinuousAt (fun u => Complex.sqrt (z u)) x :=
  (Complex.continuousAt_sqrt (Or.inr him)).comp hz

private theorem algebraic_zero_iff {n : ℕ} (e : Fin n → Scalar (n+1)) (t : ℝ) (y : Fin n → ℝ) :
    algebraicValue e t y=0 ↔ ∀i,(e i).eval (Fin.cons t y)=0 := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

/-- A function-level period IVT over the certified algebraic family. -/
theorem check_sound {n : ℕ} (equations : Fin n → Scalar (n+1))
    (J : (Fin (n+1) → ℝ) → ℝ) (C : Certificate n)
    (hcontinuous : ∀ (g : Icc (C.tlo : ℝ) C.thi → (Fin n → ℝ)), Continuous g →
      (∀ t,InBox C.wide.lo C.wide.hi (g t)) →
      (∀ t i,(equations i).eval (Fin.cons t.val (g t))=0) →
      Continuous (fun t => J (Fin.cons t.val (g t))))
    (hleft : ∀y,InBox C.left.lo C.left.hi y →
      (∀i,(equations i).eval (Fin.cons (C.tlo:ℝ) y)=0) → C.leftValue.Contains (J (Fin.cons (C.tlo : ℝ) y)))
    (hright : ∀y,InBox C.right.lo C.right.hi y →
      (∀i,(equations i).eval (Fin.cons (C.thi:ℝ) y)=0) → C.rightValue.Contains (J (Fin.cons (C.thi : ℝ) y)))
    (hcheck : C.check equations=true) :
    ∃g : Icc (C.tlo : ℝ) C.thi → (Fin n → ℝ),Continuous g ∧
      (∀t,InBox C.wide.lo C.wide.hi (g t) ∧ ∀y,InBox C.wide.lo C.wide.hi y →
        ((∀i,(equations i).eval (Fin.cons t.val y)=0) ↔ y=g t)) ∧
      ∃t,J (Fin.cons t.val (g t))=0 := by
  obtain ⟨horder,hwide,hleftC,hrightC,hsubleft,hsubright,hsigns⟩ := C.check_spec equations hcheck
  obtain ⟨g,hgc,hg⟩ := C.wide.continuous_family equations C.tlo C.thi hwide
  have horderR : (C.tlo : ℝ)≤C.thi := by exact_mod_cast horder
  let T := Icc (C.tlo : ℝ) C.thi
  let t0 : T := ⟨C.tlo,⟨le_rfl,horderR⟩⟩
  let t1 : T := ⟨C.thi,⟨horderR,le_rfl⟩⟩
  have hbox0 : InBox C.left.lo C.left.hi (g t0) :=
    C.left.sharp_mem C.wide equations C.tlo hsubleft hleftC (g t0)
      (fun z hz hzero => ((hg t0).2 z hz).mp hzero)
  have hbox1 : InBox C.right.lo C.right.hi (g t1) :=
    C.right.sharp_mem C.wide equations C.thi hsubright hrightC (g t1)
      (fun z hz hzero => ((hg t1).2 z hz).mp hzero)
  let H : T → ℝ := fun t => J (Fin.cons t.val (g t))
  have hH : Continuous H := hcontinuous g hgc (fun t => (hg t).1) (fun t i => by
    have he := ((hg t).2 (g t) (hg t).1).mpr rfl
    exact congrFun he i)
  have h0 : C.leftValue.Contains (H t0) := hleft (g t0) hbox0 (fun i => by
    exact congrFun (((hg t0).2 (g t0) (hg t0).1).mpr rfl) i)
  have h1 : C.rightValue.Contains (H t1) := hright (g t1) hbox1 (fun i => by
    exact congrFun (((hg t1).2 (g t1) (hg t1).1).mpr rfl) i)
  refine ⟨g,hgc,?_,?_⟩
  · intro t
    refine ⟨(hg t).1,fun y hy => ?_⟩
    rw [← algebraic_zero_iff]
    exact (hg t).2 y hy
  · letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
    rcases hsigns with hsign|hsign
    · have hneg : (C.leftValue.hi : ℝ)<0 := by exact_mod_cast hsign.1
      have hpos : (0 : ℝ)<C.rightValue.lo := by exact_mod_cast hsign.2
      have hz : (0 : ℝ)∈H '' (univ : Set T) :=
        isPreconnected_univ.intermediate_value (mem_univ t0) (mem_univ t1) hH.continuousOn
          ⟨h0.2.trans hneg.le,hpos.le.trans h1.1⟩
      obtain ⟨t,_,ht⟩ := hz
      exact ⟨t,ht⟩
    · have hneg : (C.rightValue.hi : ℝ)<0 := by exact_mod_cast hsign.1
      have hpos : (0 : ℝ)<C.leftValue.lo := by exact_mod_cast hsign.2
      have hz : (0 : ℝ)∈H '' (univ : Set T) :=
        isPreconnected_univ.intermediate_value (mem_univ t1) (mem_univ t0) hH.continuousOn
          ⟨h1.2.trans hneg.le,hpos.le.trans h0.1⟩
      obtain ⟨t,_,ht⟩ := hz
      exact ⟨t,ht⟩

#print axioms integral_continuous
#print axioms sqrt_continuousAt_of_im_ne_zero
#print axioms check_sound
end CatalanCore.Uniform.Decay.Machine.Direct
