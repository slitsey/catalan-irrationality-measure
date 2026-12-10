module

public import CatalanCore.Uniform.Decay.Machine.Curve
public import CatalanCore.Uniform.Decay.Machine.Eval.RouteInterval

@[expose] public section

/-!# ev-route: the computed part of the route check

Stage 1 of the route check (DF05 P9, U1): what is certified from the parameter box alone with rational
interval arithmetic.

* Every log term `c · log (e x)` of the row has `e > 0` over the whole box (`logTermsPositive`).
* The leg geometry check for rows with period terms
  (legs avoid branch and pole regions, `∂P/∂y ≠ 0` along the lift, existence of the lift) is the computed
  `trackRealisation` in `Eval/Assemble.lean`, where the full `routeAdmissible` is defined. A missing case is
  absent, never admitted (ruling Q-H). See NOTES-ev-route.md.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormScalarExpr)

/-- The interval of a closed-form scalar over the parameter box. -/

def scalarEnclosure {n : ℕ} (b : CertifiedParameters n) (p : ClosedFormScalarExpr n) : RatInterval :=
  ivPoly (List.finRange n) b.boxes p

theorem scalarEnclosure_sound {n : ℕ} (b : CertifiedParameters n) (p : ClosedFormScalarExpr n)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    (scalarEnclosure b p).Contains (sturmScalarValue x p) :=
  contains_ivPoly ⟨List.nodup_finRange n, List.mem_finRange⟩ hx p

/-- Every log argument of the row is positive on the box. -/

def logTermsPositive {n : ℕ} (b : CertifiedParameters n) (r : NormalizationRow n) : Bool :=
  r.logTerms.all fun l => (scalarEnclosure b l.2).strictPositive

theorem logTermsPositive_sound {n : ℕ} (b : CertifiedParameters n) (r : NormalizationRow n)
    (h : logTermsPositive b r = true) {x : Fin n → ℝ} (hx : b.Mem x) :
    ∀ l ∈ r.logTerms, 0 < sturmScalarValue x l.2 := fun l hl =>
  RatInterval.pos_of_strictPositive (List.all_eq_true.mp h l hl) (scalarEnclosure_sound b l.2 hx)

/-- The rational enclosure of the real base point of place `i` over the box (DF08 DESIGN-TS4B-FEET A3 item 1):
`some` only for a finite base whose imaginary part encloses to `[0, 0]`, a real point (a foot, a real
crossing). The kernel checks read a place end of the EP through this enclosure; `placeReal` (Trial.lean) is
the point it encloses at the solved parameters. -/

def IntrinsicSolvedCurveData.placeEncl {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (i : ℕ) : Option RatInterval :=
  match c.marking.places[i]? with
  | some ⟨.finite w, _⟩ =>
      if (scalarEnclosure b w.imagPart).lo = 0 ∧ (scalarEnclosure b w.imagPart).hi = 0 then
        some (scalarEnclosure b w.realPart) else none
  | _ => none

/-- Soundness of `placeEncl`: at every point of the box the base of place `i` is finite and real, and its real
part lies in the enclosure (from `scalarEnclosure_sound` on the real and imaginary parts). -/
theorem IntrinsicSolvedCurveData.placeEncl_sound {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (i : ℕ) {I : RatInterval} {x : Fin n → ℝ}
    (h : c.placeEncl b i = some I) (hx : b.Mem x) :
    ∃ w sel, c.marking.places[i]? = some ⟨.finite w, sel⟩ ∧ (cpt x w).im = 0 ∧
      I.Contains (cpt x w).re := by
  unfold IntrinsicSolvedCurveData.placeEncl at h
  rcases hp : c.marking.places[i]? with _ | ⟨base, sel⟩
  · rw [hp] at h
    simp at h
  · rw [hp] at h
    cases base with
    | infinity => simp at h
    | finite w =>
      dsimp only at h
      by_cases hz : (scalarEnclosure b w.imagPart).lo = 0 ∧ (scalarEnclosure b w.imagPart).hi = 0
      · simp only [hz.1, hz.2, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨w, sel, rfl, ?_, scalarEnclosure_sound b w.realPart hx⟩
        obtain ⟨h1, h2⟩ := scalarEnclosure_sound b w.imagPart hx
        rw [hz.1] at h1
        rw [hz.2] at h2
        show sturmScalarValue x w.imagPart = 0
        push_cast at h1 h2
        exact le_antisymm h2 h1
      · simp [hz] at h

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.contains_ivPoly
