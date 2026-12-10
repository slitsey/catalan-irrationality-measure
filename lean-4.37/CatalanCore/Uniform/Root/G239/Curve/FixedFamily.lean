module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Family

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.SolveAux
open CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open Set

theorem krawczyk_carrier_compact {n : ℕ} (C : KrawczykCert n) : IsCompact C.carrier := by
  have he : C.carrier = Icc (fun i => C.realCentre i - (C.radius i : ℝ))
      (fun i => C.realCentre i + (C.radius i : ℝ)) := by
    ext x
    constructor
    · intro h
      constructor <;> intro i <;> have hi := abs_le.mp (h i) <;> linarith
    · intro h i
      apply abs_le.mpr
      have hl := h.1 i
      have hu := h.2 i
      constructor <;> linarith
  rw [he]
  exact isCompact_Icc

/-- One uniform preconditioned defect check gives a continuous algebraic
solution family. The bounds may come from the existing integer trace checker. -/
theorem continuous_family_of_defectCheck {n : ℕ} (C : KrawczykCert n)
    (defect : Fin n → RatInterval) (checked : defectCheck C defect = true)
    (e : Fin n → Scalar (n + 1)) (lo hi : ℚ)
    (residual : ∀ t ∈ Icc (lo : ℝ) hi, ∀ i,
      (defect i).Contains (∑ k, (C.preconditioner i k : ℝ) *
        algebraicValue e t C.realCentre k))
    (jacobian : ∀ t ∈ Icc (lo : ℝ) hi, ∀ x ∈ C.carrier, ∀ i j,
      (C.jacobian i j).Contains (algebraicDerivative e t x (Pi.single j 1) i)) :
    ∃ g : Icc (lo : ℝ) hi → (Fin n → ℝ), Continuous g ∧
      ∀ t, g t ∈ C.carrier ∧ ∀ y, y ∈ C.carrier →
        (algebraicValue e t.val y = 0 ↔ y = g t) := by
  classical
  let T := Icc (lo : ℝ) hi
  let K := C.carrier
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (krawczyk_carrier_compact C)
  let F : T × K → (Fin n → ℝ) := fun p => algebraicValue e p.1.val p.2.val
  have hpack : Continuous (fun p : T × K =>
      (Fin.cons p.1.val p.2.val : Fin (n + 1) → ℝ)) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_subtypeVal.comp continuous_fst
    · exact (continuous_apply k).comp (continuous_subtypeVal.comp continuous_snd)
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    exact (Scalar.contDiff (e i)).continuous.comp hpack
  have hex : ∀ t : T, ∃! y : K, F (t, y) = 0 := by
    intro t
    obtain ⟨y, hy, huniq⟩ := defectCheck_sound defect checked
      (algebraicValue e t.val) (algebraicDerivative e t.val)
      (fun x _ => (algebraic_hasFDerivAt e t.val x).hasFDerivWithinAt)
      (residual t.val t.property) (jacobian t.val t.property)
    refine ⟨⟨y, hy.1⟩, hy.2, ?_⟩
    intro z hz
    apply Subtype.ext
    exact huniq z.val ⟨z.property, hz⟩
  obtain ⟨g, hg, hzero, huniq⟩ := continuous_zero_section F hF hex
  refine ⟨fun t => (g t).val, continuous_subtypeVal.comp hg, ?_⟩
  intro t
  refine ⟨(g t).property, fun y hy => ⟨?_, ?_⟩⟩
  · intro hz
    exact congrArg Subtype.val (huniq t ⟨y, hy⟩ hz)
  · intro he
    rw [he]
    exact hzero t

#print axioms krawczyk_carrier_compact
#print axioms continuous_family_of_defectCheck

end CatalanCore.Uniform.Root.G239.Curve
