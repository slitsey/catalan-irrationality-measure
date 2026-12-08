module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Analytic
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Program
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Box

@[expose] public section
set_option maxHeartbeats 800000
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux
open Filter Topology

noncomputable def norm1C (z : ℂ) : ℝ := |z.re| + |z.im|
noncomputable def normMaxC (z : ℂ) : ℝ := max |z.re| |z.im|
noncomputable def realDev {n : ℕ} (p : List (Term n))
    (u : (Fin n → ℝ) × (Fin n → ℝ)) (T W r : ℝ) : ℝ :=
  absVal p (fun k => |u.1 k| + u.2 k) T (W + r) - absVal p (fun k => |u.1 k|) T W

@[simp] theorem norm1C_toC (c : Gaussian) : norm1C (toC c) = (abs1 c : ℝ) := by simp [norm1C, abs1, toC]
@[simp] theorem normMaxC_toC (c : Gaussian) : normMaxC (toC c) = (absM c : ℝ) := by simp [normMaxC, absM, toC]

 theorem norm1C_continuous : Continuous norm1C := by unfold norm1C; fun_prop
 theorem normMaxC_continuous : Continuous normMaxC := by unfold normMaxC; fun_prop
 theorem realDev_continuous {n : ℕ} (p : List (Term n)) (T W r : ℝ) : Continuous (fun u => realDev p u T W r) := by
  unfold realDev
  have h1 : Continuous (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((fun k => |u.1 k| + u.2 k), (T, W + r))) := by fun_prop
  have h0 : Continuous (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((fun k => |u.1 k|), (T, W))) := by fun_prop
  exact ((absVal_continuous p).comp h1).sub ((absVal_continuous p).comp h0)

/-- Strict analytic tests at a real midpoint and half-width; the geometric clauses are rational. -/
structure StrictCertificate {n : ℕ} (A : CurveIntegral n) (M : ℕ) (ρ R : ℚ) (c : Gaussian)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) : Prop where
  derivative : polyVal (derivY A.P) u.1 (1 / 2) (toC c) ≠ 0
  slope : norm1C ((polyVal (derivY A.P) u.1 (1 / 2) (toC c))⁻¹) *
    realDev (derivY A.P) u 1 (abs1 c) (5 * (ρ : ℝ)) < 1 / 16
  residual : (8 / 7 : ℝ) * norm1C ((polyVal (derivY A.P) u.1 (1 / 2) (toC c))⁻¹) *
    (norm1C (polyVal A.P u.1 (1 / 2) (toC c)) + realDev A.P u 1 (abs1 c) 0) < ρ
  cells : ∀ i j : Fin (M + 1),
    sq (sub (node A.y₀ M R i j) A.y₀) > (R + 4 * R / M) ^ 2 ∨
    ((4 * R / M : ℚ) ≤ 5 * ρ ∧ sq (sub (node A.y₀ M R i j) c) ≤ (5 * ρ - 4 * R / M) ^ 2) ∨
    realDev A.P u (1 / 2) (abs1 (node A.y₀ M R i j)) (4 * R / M) <
      normMaxC (polyVal A.P u.1 (1 / 2) (toC (node A.y₀ M R i j)))

 theorem StrictCertificate.eventually {n : ℕ} {A : CurveIntegral n} {M : ℕ} {ρ R : ℚ} {c : Gaussian}
    {u : (Fin n → ℝ) × (Fin n → ℝ)} (h : StrictCertificate A M ρ R c u) :
    ∀ᶠ u' in 𝓝 u, StrictCertificate A M ρ R c u' := by
  have hpoly (p : List (Term n)) (z : ℂ) : Continuous (fun u : (Fin n → ℝ) × (Fin n → ℝ) => polyVal p u.1 (1 / 2) z) :=
    (polyVal_continuous p).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_const))
  have hq : ContinuousAt (fun u : (Fin n → ℝ) × (Fin n → ℝ) => (polyVal (derivY A.P) u.1 (1 / 2) (toC c))⁻¹) u :=
    (hpoly (derivY A.P) (toC c)).continuousAt.inv₀ h.derivative
  have hs : ContinuousAt (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
      norm1C ((polyVal (derivY A.P) u.1 (1 / 2) (toC c))⁻¹) *
        realDev (derivY A.P) u 1 (abs1 c) (5 * (ρ : ℝ))) u :=
    (norm1C_continuous.continuousAt.comp hq).mul (realDev_continuous (derivY A.P) 1 (abs1 c) (5 * (ρ : ℝ))).continuousAt
  have hr : ContinuousAt (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
      (8 / 7 : ℝ) * norm1C ((polyVal (derivY A.P) u.1 (1 / 2) (toC c))⁻¹) *
        (norm1C (polyVal A.P u.1 (1 / 2) (toC c)) + realDev A.P u 1 (abs1 c) 0)) u :=
    (continuousAt_const.mul (norm1C_continuous.continuousAt.comp hq)).mul
      ((norm1C_continuous.comp (hpoly A.P (toC c))).continuousAt.add (realDev_continuous A.P 1 (abs1 c) 0).continuousAt)
  have hcells : ∀ᶠ u' in 𝓝 u, ∀ i j : Fin (M + 1),
      sq (sub (node A.y₀ M R i j) A.y₀) > (R + 4 * R / M) ^ 2 ∨
      ((4 * R / M : ℚ) ≤ 5 * ρ ∧ sq (sub (node A.y₀ M R i j) c) ≤ (5 * ρ - 4 * R / M) ^ 2) ∨
      realDev A.P u' (1 / 2) (abs1 (node A.y₀ M R i j)) (4 * R / M) <
        normMaxC (polyVal A.P u'.1 (1 / 2) (toC (node A.y₀ M R i j))) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    rcases h.cells i j with ho | hi | hz
    · exact Filter.Eventually.of_forall fun _ => Or.inl ho
    · exact Filter.Eventually.of_forall fun _ => Or.inr (Or.inl hi)
    · exact ((realDev_continuous A.P (1 / 2) (abs1 (node A.y₀ M R i j)) (4 * R / M)).continuousAt.eventually_lt
        (normMaxC_continuous.comp (hpoly A.P (toC (node A.y₀ M R i j)))).continuousAt hz).mono
        (fun _ hu => Or.inr (Or.inr hu))
  filter_upwards [(hpoly (derivY A.P) (toC c)).continuousAt.eventually_ne h.derivative,
    hs.eventually_lt continuousAt_const h.slope, hr.eventually_lt continuousAt_const h.residual, hcells]
    with u' hd hs' hr' hc
  exact ⟨hd, hs', hr', hc⟩

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
