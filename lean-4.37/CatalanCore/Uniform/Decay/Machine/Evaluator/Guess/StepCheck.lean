module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Integral
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Propose
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Majorants
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Guess

open MeasureTheory Set

def midpoint {n : ℕ} (lo hi : Fin n → ℚ) : Fin n → ℚ := fun k => (lo k + hi k) / 2
def halfwidth {n : ℕ} (lo hi : Fin n → ℚ) : Fin n → ℚ := fun k => (hi k - lo k) / 2

theorem midpoint_box {n : ℕ} (lo hi : Fin n → ℚ) (x : Fin n → ℝ) (hx : InBox lo hi x) (k : Fin n) :
    |x k - (midpoint lo hi k : ℝ)| ≤ (halfwidth lo hi k : ℝ) := by
  obtain ⟨hl, hh⟩ := hx k
  simp only [midpoint, halfwidth, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def movement {n : ℕ} (f : List (Term n)) (xd wd : Fin n → ℚ) (W R : ℚ) : ℚ :=
  majorant f (fun k => |xd k| + wd k) 1 (W + R) - majorant f (fun k => |xd k|) 1 W

theorem movement_cast {n : ℕ} (f : List (Term n)) (xd wd : Fin n → ℚ) (W R : ℚ) :
    (movement f xd wd W R : ℝ) =
      absVal f (|fun k => (xd k : ℝ)| + fun k => (wd k : ℝ)) 1 ((W : ℝ) + R) -
        absVal f |fun k => (xd k : ℝ)| 1 W := by
  simp [movement, majorant, absVal, Function.comp_def, Pi.add_apply, Pi.abs_apply,EvaluatorSparse.parameterProduct_eq]

def stepScalarTests (p : Params) (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (β : Fast.Bounds)
    (δS δR δN δD : ℚ) : Prop :=
  let q := coefficient f.B f.q
  let r := 2*p.ρ
  0 < f.h ∧ 0 ≤ f.t₀ - f.h ∧ f.t₀ + f.h ≤ 1 ∧
  f.t₀ - f.h ≤ min a b ∧ max a b ≤ f.t₀ + f.h ∧
  0 ≤ p.ρ ∧ p.ρ < r ∧ 0 ≤ δS ∧ 0 ≤ β.εR + δR ∧
  abs1 q * δS ≤ 1 / 16 ∧ 8 / 7 * abs1 q * (β.εR + δR) ≤ p.ρ ∧
  δD < β.κ ∧ β.εE + δN + β.WG * δD ≤ (p.ε / 2) * (β.κ - δD) ∧
  abs1 (gsub w (seriesValue f.B f.Y ((a - f.t₀) / f.h))) + p.ρ ≤ r ∧
  (((a - f.t₀) / f.h = -1 ∧ (b - f.t₀) / f.h = 1) ∨
    ((a - f.t₀) / f.h = 1 ∧ (b - f.t₀) / f.h = -1)) ∧
  abs1 (gsub (rawIntegral f a) (coefficient f.B (Propose.encode f.B (rawIntegral f a)))) ≤ |b - a| * (p.ε / 2)


instance (p : Params) (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (β : Fast.Bounds) (S R N D : ℚ) :
    Decidable (stepScalarTests p a b w f β S R N D) := by unfold stepScalarTests; infer_instance

def stepTests {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (β : Fast.Bounds) : Prop :=
  let xd := midpoint lo hi
  let wd := halfwidth lo hi
  let q := coefficient f.B f.q
  let r := 2 * p.ρ
  let δS := movement (derivY A.P) xd wd β.W r
  let δR := movement A.P xd wd β.W 0
  let δN := movement A.num xd wd β.W p.ρ
  let δD := movement A.den xd wd β.W p.ρ
  stepScalarTests p a b w f β δS δR δN δD

instance {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (β : Fast.Bounds) :
    Decidable (stepTests A lo hi p a b w f β) := by unfold stepTests; infer_instance

theorem MajorantPair.movementValue_prepare {n : ℕ} (f : List (Term n))
    (xd wd : Fin n → ℚ) (W R : ℚ) :
    (MajorantPair.prepare f xd wd).movementValue W R=movement f xd wd W R := by
  simp only [MajorantPair.prepare,MajorantPair.movementValue,eval_majorantCoefficients,movement]

def cachedStepTests (p : Params) (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (β : Fast.Bounds)
    (c : StepMajorants) : Prop :=
  stepScalarTests p a b w f β (c.derivative.movementValue β.W (2*p.ρ))
    (c.residual.movementValue β.W 0) (c.numerator.movementValue β.W p.ρ)
    (c.denominator.movementValue β.W p.ρ)
instance (p : Params) (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (β : Fast.Bounds) (c : StepMajorants) :
    Decidable (cachedStepTests p a b w f β c) := by unfold cachedStepTests; infer_instance

theorem cachedStepTests_eq {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (β : Fast.Bounds) :
    cachedStepTests p a b w f β (prepareStepMajorants A (midpoint lo hi) (halfwidth lo hi)) =
      stepTests A lo hi p a b w f β := by
  simp only [cachedStepTests,prepareStepMajorants,MajorantPair.movementValue_prepare,stepTests]

def checkStepPrepared {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (cached : Fast.Prepared n) : Option Step := do
  let β ← f.bounds cached
  if stepTests A lo hi p a b w f β then
    some ⟨seriesValue f.B f.Y ((b - f.t₀) / f.h),
      coefficient f.B (Propose.encode f.B (rawIntegral f a))⟩
  else none

def checkStepPreparedCached {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (cached : Fast.Prepared n) (c : StepMajorants) : Option Step := do
  let β ← f.bounds cached
  if cachedStepTests p a b w f β c then
    some ⟨seriesValue f.B f.Y ((b-f.t₀)/f.h),
      coefficient f.B (Propose.encode f.B (rawIntegral f a))⟩
  else none

theorem checkStepPreparedCached_eq {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : Gaussian) (f : Fast.Piece) (cached : Fast.Prepared n) :
    checkStepPreparedCached A lo hi p a b w f cached (prepareStepMajorants A (midpoint lo hi) (halfwidth lo hi)) =
      checkStepPrepared A lo hi p a b w f cached := by
  unfold checkStepPreparedCached checkStepPrepared
  simp only [cachedStepTests_eq]

def checkStep {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : Gaussian) (f : Fast.Piece) : Option Step :=
  checkStepPrepared A lo hi p a b w f (Fast.prepare A (midpoint lo hi))

theorem checkStep_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {a b : ℚ} {w : Gaussian} {f : Fast.Piece} {s : Step}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hs : checkStep A lo hi p a b w f = some s) : s.Sound A lo hi p a b w := by
  unfold checkStep checkStepPrepared at hs
  cases hβ : f.bounds (Fast.prepare A (midpoint lo hi)) with
  | none => simp [hβ] at hs
  | some β =>
    simp only [hβ, Option.bind_eq_bind, Option.bind_some] at hs
    split at hs
    next ht =>
      cases Option.some.inj hs
      obtain ⟨hh, h0, h1, hab0, hab1, hρ, hρr, hδS, hδR, hS, hR, hκ, hE, hlink, hnorm, hI⟩ := ht
      let xd := midpoint lo hi
      let wd := halfwidth lo hi
      let Φ : ℝ → ℂ := fun t => Fast.polyAt f.B f.Y ((t - f.t₀) / f.h)
      let G : ℝ → ℂ := fun t => Fast.polyAt f.B f.G ((t - f.t₀) / f.h)
      let q := toC (coefficient f.B f.q)
      have hcontY : Continuous Φ :=
        (continuous_polyAt f.B f.Y).comp ((continuous_id.sub continuous_const).div_const _)
      have hcontG : Continuous G :=
        (continuous_polyAt f.B f.G).comp ((continuous_id.sub continuous_const).div_const _)
      have bounds (t : ℝ) (ht : t ∈ uIcc (a : ℝ) b) :=
        Fast.Piece.bounds_sound hβ hh h0 h1 t (show |t - (f.t₀ : ℝ)| ≤ (f.h : ℝ) from by
          change min (a : ℝ) b ≤ t ∧ t ≤ max (a : ℝ) b at ht
          have hl : (f.t₀ : ℝ) - f.h ≤ min (a : ℝ) b := by exact_mod_cast hab0
          have hu : max (a : ℝ) b ≤ (f.t₀ : ℝ) + f.h := by exact_mod_cast hab1
          exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      refine ⟨Φ, G, (2 * p.ρ : ℚ), (p.ε / 2 : ℚ), ?_, ?_, ?_, ?_⟩
      · apply CurveIntegral.pieceOK (xd := fun k => (xd k : ℝ)) (wd := fun k => (wd k : ℝ))
          (q := q) (W := β.W) (WG := β.WG) (εR := β.εR) (εE := β.εE) (κ := β.κ)
        · exact ⟨by exact_mod_cast ha.1.le, by exact_mod_cast ha.2.le⟩
        · exact ⟨by exact_mod_cast hb.1.le, by exact_mod_cast hb.2.le⟩
        · exact midpoint_box lo hi
        · exact hcontY.continuousOn
        · exact hcontG.intervalIntegrable _ _
        · exact_mod_cast hρ
        · exact_mod_cast hρr
        · intro t ht; exact (bounds t ht).1
        · intro t ht; exact (bounds t ht).2.1
        · intro t ht; simpa [q, coefficient_cast] using (bounds t ht).2.2.1
        · rw [← movement_cast]
          have hs' := (Rat.cast_le (K := ℝ)).mpr hS
          push_cast at hs'
          exact (mul_le_mul_of_nonneg_right (norm_toC_le _) (by exact_mod_cast hδS)).trans
            (by simpa [xd, wd] using hs')
        · intro t ht; exact (bounds t ht).2.2.2.1
        · have hd : 0 ≤ (β.εR : ℝ) + (movement A.P xd wd β.W 0 : ℝ) := by exact_mod_cast hδR
          have hq := norm_toC_le (coefficient f.B f.q)
          have hr : (8 / 7 : ℝ) * (abs1 (coefficient f.B f.q) : ℝ) *
              ((β.εR : ℝ) + movement A.P xd wd β.W 0) ≤ p.ρ := by
            have hr' := (Rat.cast_le (K := ℝ)).mpr hR
            push_cast at hr'
            simpa [xd, wd] using hr'
          simp only [movement_cast, Rat.cast_zero, add_zero] at hd hr
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) hd).trans hr
        · intro t ht; exact (bounds t ht).2.2.2.2.1
        · intro t ht; exact (bounds t ht).2.2.2.2.2
        · rw [← movement_cast]; exact_mod_cast hκ
        · simp only [← movement_cast]; exact_mod_cast hE
      · simpa [Φ] using (seriesValue_cast f.B f.Y ((b - f.t₀) / f.h)).symm
      · have hn := norm_toC_le (gsub w (seriesValue f.B f.Y ((a - f.t₀) / f.h)))
        rw [toC_gsub, seriesValue_cast] at hn
        have hl : (abs1 (gsub w (seriesValue f.B f.Y ((a - f.t₀) / f.h))) : ℝ) + p.ρ ≤
            ((2 * p.ρ : ℚ) : ℝ) := by exact_mod_cast hlink
        have hn' : ‖toC w - Φ (a : ℝ)‖ ≤
            (abs1 (gsub w (seriesValue f.B f.Y ((a - f.t₀) / f.h))) : ℝ) := by
          simpa [Φ] using hn
        linarith
      · have hi' := (Rat.cast_le (K := ℝ)).mpr hI
        push_cast at hi'
        have hn := norm_toC_le (gsub (rawIntegral f a)
          (coefficient f.B (Propose.encode f.B (rawIntegral f a))))
        rw [toC_gsub] at hn
        change ‖(∫ t in (a : ℝ)..b, Fast.polyAt f.B f.G ((t - f.t₀) / f.h)) - _‖ + _ ≤ _
        rw [rawIntegral_sound f a b (ne_of_gt hh) hnorm]
        push_cast
        linarith
    next ht => simp at hs

end CatalanCore.Uniform.Decay.Machine.Guess

