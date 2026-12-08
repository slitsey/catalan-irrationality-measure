module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Arithmetic
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Search.StepAux

open StartAux

/-- All quantities used by the constant simple step, computed in exact rationals. -/
structure Data where
  c : Gaussian
  q : Gaussian
  g : Gaussian
  W : ℚ
  WG : ℚ
  εR : ℚ
  εE : ℚ
  κ : ℚ
  slope : ℚ

/-- Bounds for any constants; their validity does not depend on how Newton chose them. -/
def candidate {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (a b : ℚ) (c q g : Gaussian) : Data :=
  let xd := midpoint lo hi
  let S := eval (derivY A.P) xd a c
  let N := eval A.num xd a c
  let D := eval A.den xd a c
  let W := abs1 c
  let WG := abs1 g
  let h := |b - a|
  let dp := dev A.P lo hi a h W 0
  let dn := dev A.num lo hi a h W 0
  let dd := dev A.den lo hi a h W 0
  ⟨c, q, g, W, WG, abs1 (eval A.P xd a c) + dp,
    abs1 (sub N (mul g D)) + dn + WG * dd,
    absM D - dd,
    abs1 (sub (1, 0) (mul q S)) + abs1 q * dev (derivY A.P) lo hi a h W 0⟩

/-- One Newton correction, followed by the bounds for a constant piece. -/
def data {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (a b : ℚ) (w : Gaussian) : Option Data := do
  let xd := midpoint lo hi
  let dw := eval (derivY A.P) xd a w
  if StartAux.sq dw = 0 then none else do
    let c := sub w (mul (eval A.P xd a w) (inv dw))
    let S := eval (derivY A.P) xd a c
    let N := eval A.num xd a c
    let D := eval A.den xd a c
    if StartAux.sq S = 0 ∨ StartAux.sq D = 0 then none else
      some (candidate A lo hi a b c (inv S) (mul N (inv D)))
/-- The finite rational tests for `pieceOK`, including the incoming link. -/
def Accept {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (w : Gaussian) (d : Data) : Prop :=
  (∀ k, lo k ≤ hi k) ∧ 0 ≤ p.ρ ∧ p.ρ < 5 * p.ρ ∧
  d.slope ≤ 1 / 16 ∧
  abs1 d.q * dev (derivY A.P) lo hi 1 0 d.W (5 * p.ρ) ≤ 1 / 16 ∧
  8 / 7 * abs1 d.q * (d.εR + dev A.P lo hi 1 0 d.W 0) ≤ p.ρ ∧
  dev A.den lo hi 1 0 d.W p.ρ < d.κ ∧
  d.εE + dev A.num lo hi 1 0 d.W p.ρ + d.WG * dev A.den lo hi 1 0 d.W p.ρ ≤
    p.ε * (d.κ - dev A.den lo hi 1 0 d.W p.ρ) ∧
  abs1 (sub w d.c) + p.ρ ≤ 5 * p.ρ

instance {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (w : Gaussian) (d : Data) : Decidable (Accept A lo hi p w d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Constant fallback; its returned integral is the exact integral of the constant. -/
def run {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (a b : ℚ) (w : Gaussian) : Option Step := do
  let d ← data A lo hi a b w
  if Accept A lo hi p w d then some ⟨d.c, scale (b - a) d.g⟩ else none

end CatalanCore.Uniform.Decay.Machine.Search.StepAux


