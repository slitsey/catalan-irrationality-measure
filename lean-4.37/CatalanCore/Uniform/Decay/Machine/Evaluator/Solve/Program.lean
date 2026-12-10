module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Box
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.ExpressionDerivative
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Evaluate
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.PolynomialCode

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open CatalanCore.Uniform.Decay.CurveSign MeasureTheory Set Filter
open scoped Topology

/-- A square polynomial system in parameters and a finite integral family. -/
structure System (n m : ℕ) where
  integrals : Fin m → CurveIntegral n
  equations : Fin n → Expr n m
  derivativeC : Fin m → Fin n → ℚ
  derivativeS : Fin m → Fin n → ℚ

def System.derivative {n m : ℕ} (S : System n m) (s : Fin m) (k : Fin n) : CurveIntegral n :=
  parameterDerivative (S.integrals s) k (S.derivativeC s k) (S.derivativeS s k)

structure Settings (n m : ℕ) where
  centre : Fin m → Params
  values : Fin m → Params
  derivatives : Fin m → Fin n → Params
  contraction : ℚ

def centre {n : ℕ} (lo hi : Fin n → ℚ) : Fin n → ℚ := fun i => (lo i+hi i)/2

/-- All numerical work: original integrals at the centre and over the box, followed by the
algebraically derived partial integrals over the box and interval forward AD. -/
def certificate {n m : ℕ} (S : System n m) (lo hi : Fin n → ℚ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (p : Settings n m) : Option (KrawczykCert n) := do
  let vc ← gather m (fun s => sample (S.integrals s) (centre lo hi) (centre lo hi) (p.centre s))
  let vb ← gather m (fun s => sample (S.integrals s) lo hi (p.values s))
  let db ← gather m (fun s => gather n (fun k => sample (S.derivative s k) lo hi (p.derivatives s k)))
  let res := fun i => ((S.equations i).jet (fun k => RatInterval.point (centre lo hi k)) vc
    (fun _ _ => RatInterval.point 0)).value
  let jac := fun i j => ((S.equations i).jet (fun k => ⟨lo k, hi k⟩) vb db).column j
  return boxCertificate lo hi A B res jac p.contraction

/-- The kernel-evaluable root-existence check. Every failed evaluation rejects. -/
def solveCheck {n m : ℕ} (S : System n m) (lo hi : Fin n → ℚ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (p : Settings n m) : Bool :=
  match certificate S lo hi A B p with
  | none => false
  | some C => krawczykCheck C

noncomputable def System.integralValue {n m : ℕ} (S : System n m)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) (s : Fin m) : ℝ :=
  (∫ t in Ioo (0 : ℝ) 1, (S.integrals s).integrand x (Y s x) t).re

noncomputable def System.value {n m : ℕ} (S : System n m)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (S.equations i).value x (S.integralValue Y x)

/-- One descriptor-validity hypothesis, including the same integrable bounds for the automatic
parameter derivatives. The neighbourhood form supplies differentiation at the box faces. -/
def System.Valid {n m : ℕ} (S : System n m) (lo hi : Fin n → ℚ)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) : Prop :=
  ∀ x, InBox lo hi x → ∀ s, ∀ᶠ u in 𝓝 x,
    (S.integrals s).IsBranch u (Y s u) ∧ (S.integrals s).Bounded u (Y s u) ∧
      ∀ k, (S.derivative s k).Bounded u (Y s u)

end CatalanCore.Uniform.Decay.Machine.SolveAux
