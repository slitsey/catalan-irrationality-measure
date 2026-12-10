module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedType
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypePrimes
public import CatalanCore.Uniform.Content.Machine.M01Bridge

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Filter Finset
open scoped Polynomial Topology -- kernel-ok: notation for proof-only CS12 polynomial statements

/-- A legal native member at each index on the physical tail. The selector
may vary its mode and paired deletion list; these are family data, not scores. -/
structure TranslatedM01Members (D : TranslatedArmDesign) (N0 : ℕ) where
  mode : ℕ → TranslatedArmMode
  deleted : ℕ → List ℕ
  mode_mem : ∀ k, N0 ≤ armScale D k → mode k ∈ D.modes
  length_le : ∀ k, N0 ≤ armScale D k → (deleted k).length ≤ D.depth
  deleted_lt : ∀ k, N0 ≤ armScale D k → ∀ t ∈ deleted k, t < armScale D k

/-- The actual polynomial compiled from the selected native member. -/
noncomputable def translatedM01Polynomial (D : TranslatedArmDesign) (N0 : ℕ)
    (members : TranslatedM01Members D N0) (k : ℕ) : ℚ[X] :=
  armMemberPolynomial D (members.mode k) (armScale D k) (members.deleted k)

/-- All three CS12 source inputs are type-level facts, independent of a
root literal and its content value. This is its coefficient-score input. -/
theorem translatedM01_score (D : TranslatedArmDesign) (N0 : ℕ)
    (members : TranslatedM01Members D N0) (k : ℕ) (hk : N0 ≤ armScale D k)
    (p : ℕ) (hp : p.Prime) (j : ℕ)
    (hj : (translatedM01Polynomial D N0 members k).coeff j ≠ 0) :
    translatedValuation D (armScale D k) p ≤
      (padicValRat p ((translatedM01Polynomial D N0 members k).coeff j) : WithTop ℤ) :=
  translated_family_score D (members.mode k) (members.mode_mem k hk) (armScale D k)
    (members.deleted k) (members.length_le k hk) (members.deleted_lt k hk) p j hp hj

/-- CS12's entire conclusion, retaining its signed multiplier equality and
the exact rescaled content, decay and nonvanishing window. -/
noncomputable def TranslatedM01Conclusion (D : TranslatedArmDesign) (X : ℚ)
    (N0 : ℕ) (center : ℝ) (Q : ℕ → ℚ[X]) (Lambda Decay rho mu a b : ℝ) : Prop :=
  ∃ c : ℕ → ℚ,
    (∀ k, N0 ≤ armScale D k → 0 < c k) ∧
    (∀ k, N0 ≤ armScale D k → ∀ j, ∃ z : ℤ, c k * (Q k).coeff j = z) ∧
    (∀ k, N0 ≤ armScale D k → Q k ≠ 0 →
      c k = signedContentMultiplier (primeWindow X⁻¹ (armScale D k))
        (fun p => (translatedValuation D (armScale D k) p).untopD 0)) ∧
    (∀ eps > 0, ∃ R : ℕ, ∀ k, N0 ≤ armScale D k → R ≤ armScale D k →
      Real.log (c k : ℝ) ≤ (-Lambda+eps)*(armScale D k : ℝ)^2) ∧
    HasScaledContentD (rescaleContentFamily (contentTailFamily (armScale D) N0 center Q) c)
      (armScale D) 2 0 ∧
    HasScaledDecayD (rescaleContentFamily (contentTailFamily (armScale D) N0 center Q) c)
      (armScale D) 2 (Decay+Lambda) rho ∧
    NVWindow (rescaleContentFamily (contentTailFamily (armScale D) N0 center Q) c)
      (armScale D) mu a b

/-- Native-window CS12, with T8/T5/T7 all discharged once for the type. -/
theorem translated_native_content_to_m01 (D : TranslatedArmDesign) (hD : D.Covers)
    (N0 : ℕ) (center : ℝ) (members : TranslatedM01Members D N0) (Lambda : ℝ)
    (hContent : (Lambda : EReal) ≤ liminf (fun k : ℕ =>
      masterIntContent (translatedValuation D (armScale D k))
        (primeWindow (translatedWindow D)⁻¹ (armScale D k)) 0 (armScale D k)) atTop)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) mu a b) :
    TranslatedM01Conclusion D (translatedWindow D) N0 center
      (translatedM01Polynomial D N0 members) Lambda Decay rho mu a b := by
  exact content_to_m01 (armScale D) (translatedScale_tendsto D hD)
    (translatedValuation D) (translatedWindow D) (by exact_mod_cast translatedWindow_pos D) N0 center
    (translatedM01Polynomial D N0 members)
    (translatedM01_score D N0 members)
    (fun k _ p hp hout => translatedExterior D hD k p hp hout)
    Lambda hContent hDecay hNV

/-- CS12 on an explicit translated ConstructionType until final wiring lands.
Its exterior field is precisely the type-level T5 input, so no window-equality
or exterior callback is required from a root. -/
theorem translated_type_content_to_m01
    (T : ConstructionType GExpr.tailEmit translatedLaw)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (N0 : ℕ) (center : ℝ) (members : TranslatedM01Members D N0) (Lambda : ℝ)
    (hContent : (Lambda : EReal) ≤ liminf (fun k : ℕ =>
      masterIntContent (translatedValuation D (armScale D k))
        (primeWindow (T.window D)⁻¹ (armScale D k)) 0 (armScale D k)) atTop)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) mu a b) :
    TranslatedM01Conclusion D (T.window D) N0 center
      (translatedM01Polynomial D N0 members) Lambda Decay rho mu a b := by
  exact content_to_m01 (armScale D) (translatedScale_tendsto D hD)
    (translatedValuation D) (T.window D) (by exact_mod_cast T.window_pos D) N0 center
    (translatedM01Polynomial D N0 members)
    (translatedM01_score D N0 members)
    (fun k _ p hp hout => by
      simpa only [translatedLaw] using T.exterior D hD k p hp hout)
    Lambda hContent hDecay hNV

/-- A root supplies the actual root_contentC conclusion and its native
decay/NV facts; no coefficient-score or exterior estimate is a root input. -/
theorem translated_root_contentC_to_m01
    (T : ConstructionType GExpr.tailEmit translatedLaw)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (N0 : ℕ) (center : ℝ) (members : TranslatedM01Members D N0) (e : ClosedExpr)
    (hContent : ((T.rootValue D e).eval : EReal) ≤ liminf (fun k : ℕ =>
      masterIntContent (translatedValuation D (armScale D k))
        (primeWindow (T.window D)⁻¹ (armScale D k)) 0 (armScale D k)) atTop)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) mu a b) :
    TranslatedM01Conclusion D (T.window D) N0 center
      (translatedM01Polynomial D N0 members) (T.rootValue D e).eval Decay rho mu a b :=
  translated_type_content_to_m01 T D hD N0 center members _ hContent hDecay hNV

/-- Direct kernel-check convenience form, using the canonical shared machine. -/
theorem translated_kernel_content_to_m01
    (T : ConstructionType GExpr.tailEmit translatedLaw)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (N0 : ℕ) (center : ℝ) (members : TranslatedM01Members D N0) (e : ClosedExpr)
    (he : classIntegrateC (T.conductor D) (T.template D.compile) (T.window D) = some e)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale D) N0 center (translatedM01Polynomial D N0 members))
      (armScale D) mu a b) :
    TranslatedM01Conclusion D (T.window D) N0 center
      (translatedM01Polynomial D N0 members) (T.rootValue D e).eval Decay rho mu a b := by
  apply translated_root_contentC_to_m01 T D hD N0 center members e _ hDecay hNV
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using T.root_contentC D hD he

#print axioms translated_native_content_to_m01
#print axioms translated_type_content_to_m01
#print axioms translated_root_contentC_to_m01
#print axioms translated_kernel_content_to_m01

/-- Design-only default: the descriptor's declared first mode, without paired
deletions. A covered design supplies all legality proofs at the type level. -/
def translatedDesignM01Members (D : TranslatedArmDesign) (hD : D.Covers) (N0 : ℕ) :
    TranslatedM01Members D N0 where
  mode := fun _ => D.modes.head hD.2.2.1
  deleted := fun _ => []
  mode_mem := fun _ _ => List.head_mem hD.2.2.1
  length_le := by intro k hk; simp
  deleted_lt := by intro k hk t ht; simp at ht

noncomputable def translatedDesignM01Polynomial (D : TranslatedArmDesign) (hD : D.Covers)
    (N0 k : ℕ) : ℚ[X] :=
  translatedM01Polynomial D N0 (translatedDesignM01Members D hD N0) k

/-- C40's design-only form: a root supplies its design, root_contentC
conclusion and decay/NV, with no separate member-legality argument. -/
theorem translated_design_content_to_m01
    (T : ConstructionType GExpr.tailEmit translatedLaw)
    (D : TranslatedArmDesign) (hD : D.Covers) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (hContent : ((T.rootValue D e).eval : EReal) ≤ liminf (fun k : ℕ =>
      masterIntContent (translatedValuation D (armScale D k))
        (primeWindow (T.window D)⁻¹ (armScale D k)) 0 (armScale D k)) atTop)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale D) N0 center (translatedDesignM01Polynomial D hD N0))
      (armScale D) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale D) N0 center (translatedDesignM01Polynomial D hD N0))
      (armScale D) mu a b) :
    TranslatedM01Conclusion D (T.window D) N0 center
      (translatedDesignM01Polynomial D hD N0) (T.rootValue D e).eval Decay rho mu a b :=
  translated_root_contentC_to_m01 T D hD N0 center (translatedDesignM01Members D hD N0)
    e hContent hDecay hNV

/-- A design-only root uses the canonical kernel check directly. -/
theorem translated_design_kernel_to_m01
    (T : ConstructionType GExpr.tailEmit translatedLaw)
    (D : TranslatedArmDesign) (hD : D.Covers) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (T.conductor D) (T.template D.compile) (T.window D) = some e)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale D) N0 center (translatedDesignM01Polynomial D hD N0))
      (armScale D) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale D) N0 center (translatedDesignM01Polynomial D hD N0))
      (armScale D) mu a b) :
    TranslatedM01Conclusion D (T.window D) N0 center
      (translatedDesignM01Polynomial D hD N0) (T.rootValue D e).eval Decay rho mu a b :=
  translated_kernel_content_to_m01 T D hD N0 center (translatedDesignM01Members D hD N0)
    e he hDecay hNV

#print axioms translated_design_content_to_m01
#print axioms translated_design_kernel_to_m01

end CatalanCore.Uniform.Content.Generic.UR
