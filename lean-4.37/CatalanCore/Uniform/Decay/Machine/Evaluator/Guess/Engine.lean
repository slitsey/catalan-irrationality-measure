module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.StartCheck
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.PackedNewton
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.PreparedChecks

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Guess

structure Data (n : ℕ) where
  A : CurveIntegral n
  lo : Fin n → ℚ
  hi : Fin n → ℚ
  p : Params
  tape : PackedNewton.Prepared
  bounds : Fast.Prepared n
  c : Gaussian
  q : Gaussian
  majorants : StepMajorants

def prepare {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) : Data n :=
  let xd := midpoint lo hi
  let bounds := Fast.prepare A xd
  let tape := PackedNewton.prepareFromIntegral bounds.packed p.B
  let c := coefficient p.B (PackedNewton.root tape A.y₀)
  let q := coefficient p.B (Propose.encode p.B (ginv (value (derivY A.P) xd (1 / 2) c)))
  ⟨A, lo, hi, p, tape, bounds, c, q,PreparedChecks.prepareFromIntegral bounds.packed (halfwidth lo hi)⟩

def start {n : ℕ} (d : Data n) : Option Gaussian :=
  checkStart d.A d.lo d.hi d.p d.c d.q

def step {n : ℕ} (d : Data n) (a b : ℚ) (w : Gaussian) : Option Step :=
  let t₀ := (a + b) / 2
  let h := |b - a| / 2
  let (Y, G, q) := PackedNewton.solve d.tape d.p.m t₀ h w
  checkStepPreparedCached d.A d.lo d.hi d.p a b w ⟨t₀, h, d.p.B, Y, G, q⟩ d.bounds d.majorants

theorem start_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params} {c : ℚ × ℚ}
    (h : start (prepare A lo hi p) = some c) : A.StartOK lo hi (toC c) p.ρ := by
  exact checkStart_sound h

theorem step_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {a b : ℚ} {w : ℚ × ℚ} {s : Step} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : step (prepare A lo hi p) a b w = some s) : s.Sound A lo hi p a b w := by
  unfold step at h
  change checkStepPreparedCached A lo hi p a b w _ (Fast.prepare A (midpoint lo hi))
    (PreparedChecks.prepareFromIntegral (Fast.Packing.prepareIntegral A (midpoint lo hi)) (halfwidth lo hi))=some s at h
  rw [PreparedChecks.prepareFromIntegral_eq,checkStepPreparedCached_eq] at h
  exact checkStep_sound ha hb h

#print axioms start_sound
#print axioms step_sound

end CatalanCore.Uniform.Decay.Machine.Guess
