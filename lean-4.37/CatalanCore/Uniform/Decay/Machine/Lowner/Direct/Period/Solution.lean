module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Continuity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux SolveAux.Period Set MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

noncomputable def junctionIntegrand {D : ClassDRationalDesign} (B : BoxFormat D)
    (x : Fin B.dimension → ℝ) (s : ℝ) : ℂ :=
  let I := finiteData (B.family.data x) (B.values.J.eval x) 1 1
  I.numerator s/(I.denominator s*I.radical s)

theorem junctionIntegral_eq {D : ClassDRationalDesign} (B : BoxFormat D)
    (x : Fin B.dimension → ℝ) :
    junctionIntegral B x = (∫ s in Ioo (0:ℝ) 1,junctionIntegrand B x s).re := rfl

/-- One coordinate transport and one direct integral IVT serve every row. -/
theorem exactSolution_of_integral_certificate {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension → ℚ) {n : ℕ} (C : Certificate n)
    (equations : Fin n → Scalar (n+1))
    (coordinates : (Fin (n+1) → ℝ) → (Fin B.dimension → ℝ)) (M : ℝ)
    (hbox : ∀ t y,t ∈ Icc (C.tlo:ℝ) C.thi → InBox C.wide.lo C.wide.hi y →
      InBox lo hi (coordinates (Fin.cons t y)))
    (hrows : ∀ t y,t ∈ Icc (C.tlo:ℝ) C.thi → InBox C.wide.lo C.wide.hi y →
      (∀ i,(equations i).eval (Fin.cons t y)=0) →
      ∀ e ∈ B.geometry.characteristicRows,e.eval (coordinates (Fin.cons t y))=0)
    (hmeas : ∀ x,InBox (Fin.cons C.tlo C.wide.lo) (Fin.cons C.thi C.wide.hi) x →
      AEStronglyMeasurable (junctionIntegrand B (coordinates x))
        (volume.restrict (Ioo (0:ℝ) 1)))
    (hbound : ∀ x,InBox (Fin.cons C.tlo C.wide.lo) (Fin.cons C.thi C.wide.hi) x →
      ∀ s ∈ Ioo (0:ℝ) 1,‖junctionIntegrand B (coordinates x) s‖ ≤ M)
    (hpoint : ∀ s ∈ Ioo (0:ℝ) 1,ContinuousOn
      (fun x => junctionIntegrand B (coordinates x) s)
      {x | InBox (Fin.cons C.tlo C.wide.lo) (Fin.cons C.thi C.wide.hi) x})
    (hleft : ∀ y,InBox C.left.lo C.left.hi y →
      C.leftValue.Contains (junctionIntegral B (coordinates (Fin.cons (C.tlo:ℝ) y))))
    (hright : ∀ y,InBox C.right.lo C.right.hi y →
      C.rightValue.Contains (junctionIntegral B (coordinates (Fin.cons (C.thi:ℝ) y))))
    (hcheck : C.check equations=true) : ExactSolution B lo hi := by
  obtain ⟨t,y,ht,hy,he,hzero⟩ := check_integral_sound equations
    (fun x => junctionIntegrand B (coordinates x)) C M hmeas hbound hpoint hleft hright hcheck
  exact ⟨coordinates (Fin.cons t y),hbox t y ht hy,hrows t y ht hy he,hzero⟩

#print axioms junctionIntegral_eq
#print axioms exactSolution_of_integral_certificate
end CatalanCore.Uniform.Decay.Machine.Direct
