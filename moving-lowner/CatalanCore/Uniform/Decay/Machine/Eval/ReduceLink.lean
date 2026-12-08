module

public import CatalanCore.Uniform.Decay.Machine.Eval.ReduceLeg
public import CatalanCore.Uniform.Decay.Machine.Period

@[expose] public section

/-!# ev-reduce: the link to `Period.lean` (legs, lifts, densities)

The differential of a period term is `z^k dF` (and `dF`, `F dz`); `F' = s.value`, `F'' · velocity` is the
derivative of `s.value` along an admissible lift. Integration by parts turns `∫ z^k dF` into the moment
`∫ z^{k+1} F'' dz` of the algebraic differential, which is what the reductions of `ReduceElem` and
`ReduceEll` consume. Statements are about the integrals of `Realisation.integral` on the compact interior
pieces `[a, b]`; the end limits (`a → 0`, `b → 1`) are the finite-part and link conditions of `IsRealisation`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open MeasureTheory Set Filter Topology
open CatalanCore.Uniform.Decay.Machine

theorem legPoint_hasDerivAt (l : Leg) (t : ℝ) : HasDerivAt l.point l.velocity t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  unfold Leg.point Leg.velocity
  rcases hs : l.shape with _ | _ | _
  all_goals
    simp only [hs]
    simpa using (h1.mul_const _).const_add l.start

/-- `∫ z^k dF` over `[a, b]` of the interior of an admissible leg: the moment reduction. `ya`, `yb` are the
limits of `z^{k+1} F' / (k+1)` at the two ends. -/
theorem density_moment_reduction {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg)
    (s : SheetLift) (hl : f.LiftAdmissible x l s) (k : ℕ) {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ l.interior) {ya yb : ℂ}
    (hg : IntervalIntegrable (fun t => f.density x (.phaseDerivativeMoment k) l s t) volume a b)
    (hφ : IntervalIntegrable
      (fun t => l.point t ^ (k + 1) * (f.secondDerivative.value x (l.point t) (s.y t) * l.velocity)) volume a b)
    (ha : Tendsto (fun t => l.point t ^ (k + 1) / ((k + 1 : ℕ) : ℂ) * s.value t) (𝓝[>] a) (𝓝 ya))
    (hb : Tendsto (fun t => l.point t ^ (k + 1) / ((k + 1 : ℕ) : ℂ) * s.value t) (𝓝[<] b) (𝓝 yb)) :
    ∫ t in a..b, f.density x (.phaseDerivativeMoment k) l s t =
      (-(1 : ℂ) / ((k + 1 : ℕ) : ℂ)) *
        (∫ t in a..b, l.point t ^ (k + 1) * (f.secondDerivative.value x (l.point t) (s.y t) * l.velocity)) +
      (yb - ya) := by
  obtain ⟨-, -, hV, -⟩ := hl
  have hdens : ∀ t, f.density x (.phaseDerivativeMoment k) l s t =
      l.point t ^ k * s.value t * l.velocity := by
    intro t
    simp only [CurveForm.density, mul_assoc]
  simp only [hdens] at hg ⊢
  exact moment_by_parts hab k l.point s.value (fun t => f.secondDerivative.value x (l.point t) (s.y t) * l.velocity)
    l.velocity (fun t _ => legPoint_hasDerivAt l t) (fun t ht => hV t (hsub ht)) hg hφ ha hb

#print axioms density_moment_reduction
#print axioms legPoint_hasDerivAt

end CatalanCore.Uniform.Decay.Machine.Eval
