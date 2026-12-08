module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program
public import CatalanCore.Uniform.Decay.Class.CurveSignRealEnclosure

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open CatalanCore.Uniform.Decay.CurveSign MeasureTheory Set

/-- Gather a finite family of successful computations into a finite function. -/
def gather {α : Type} : (n : ℕ) → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some (fun i => Fin.elim0 i)
  | n+1, f => do
    let a ← f 0
    let b ← gather n (fun i => f i.succ)
    return Fin.cases a b

theorem gather_spec {α : Type} {n : ℕ} (f : Fin n → Option α) (v : Fin n → α)
    (h : gather n f = some v) : ∀ i, f i = some (v i) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    cases hf : f 0 with
    | none => simp [gather, hf, Option.bind_eq_bind] at h
    | some a =>
      cases hb : gather n (fun i => f i.succ) with
      | none => simp [gather, hf, hb, Option.bind_eq_bind] at h
      | some b =>
        simp [gather, hf, hb, Option.bind_eq_bind] at h
        subst v
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hf
        · simpa using ih _ _ hb j

/-- The only integral primitive used by the solver's executable certificate. -/
def sample {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) : Option RatInterval :=
  (evaluate A lo hi p).map fun I => ⟨I.1, I.2⟩

theorem sample_sound {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    {I : RatInterval} (h : sample A lo hi p = some I) {x : Fin n → ℝ} (hx : InBox lo hi x)
    {y : ℝ → ℂ} (hy : A.IsBranch x y) (hb : A.Bounded x y) :
    I.Contains (∫ t in Ioo (0 : ℝ) 1, A.integrand x y t).re := by
  cases he : evaluate A lo hi p with
  | none => simp only [sample, he, Option.map_none, reduceCtorEq] at h
  | some J =>
    simp only [sample, he, Option.map_some, Option.some.injEq] at h
    subst I
    exact evaluate_correct A lo hi p J he x hx y hy hb

#print axioms sample_sound

end CatalanCore.Uniform.Decay.Machine.SolveAux

