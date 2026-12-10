module

public import CatalanCore.Uniform.Root.G239.Curve.PolynomialDerivative
public import CatalanCore.Uniform.Root.G239.Curve.FixedFamily

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.SolveAux
open CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open Set

/-- The existing Krawczyk and compact zero-section theorems do not depend on
the expression syntax used to supply the equations. -/
theorem continuous_family_of_function_defectCheck {n : ℕ} (C : KrawczykCert n)
    (defect : Fin n → RatInterval) (checked : defectCheck C defect = true)
    (F : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (D : ℝ → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (lo hi : ℚ) (hF : Continuous (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2))
    (hderiv : ∀ t ∈ Icc (lo : ℝ) hi, ∀ x ∈ C.carrier,
      HasFDerivWithinAt (F t) (D t x) C.carrier x)
    (residual : ∀ t ∈ Icc (lo : ℝ) hi, ∀ i,
      (defect i).Contains (∑ k, (C.preconditioner i k : ℝ) * F t C.realCentre k))
    (jacobian : ∀ t ∈ Icc (lo : ℝ) hi, ∀ x ∈ C.carrier, ∀ i j,
      (C.jacobian i j).Contains (D t x (Pi.single j 1) i)) :
    ∃ g : Icc (lo : ℝ) hi → (Fin n → ℝ), Continuous g ∧
      ∀ t, g t ∈ C.carrier ∧ ∀ y, y ∈ C.carrier →
        (F t.val y = 0 ↔ y = g t) := by
  classical
  let T := Icc (lo : ℝ) hi
  let K := C.carrier
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (krawczyk_carrier_compact C)
  let f : T × K → (Fin n → ℝ) := fun p => F p.1.val p.2.val
  have hf : Continuous f := hF.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hex : ∀ t : T, ∃! y : K, f (t,y) = 0 := by
    intro t
    obtain ⟨y, hy, huniq⟩ := defectCheck_sound defect checked (F t.val) (D t.val)
      (hderiv t.val t.property) (residual t.val t.property) (jacobian t.val t.property)
    refine ⟨⟨y,hy.1⟩,hy.2,?_⟩
    intro z hz
    apply Subtype.ext
    exact huniq z.val ⟨z.property,hz⟩
  obtain ⟨g,hg,hzero,huniq⟩ := continuous_zero_section f hf hex
  refine ⟨fun t => (g t).val,continuous_subtypeVal.comp hg,?_⟩
  intro t
  refine ⟨(g t).property,fun y hy => ⟨?_,?_⟩⟩
  · intro hz
    exact congrArg Subtype.val (huniq t ⟨y,hy⟩ hz)
  · intro he
    rw [he]
    exact hzero t

#print axioms continuous_family_of_function_defectCheck

end CatalanCore.Uniform.Root.G239.Curve
