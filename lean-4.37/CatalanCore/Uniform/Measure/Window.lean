module

public import CatalanCore.Uniform.Measure.NV0
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!# Degree-`d` scaled content and decay, and the non-vanishing window

The degree-`d` predicates `HasScaledContentD` / `HasScaledDecayD` and `scaled_sepD` live in
`Uniform.Measure.NV0` (the old forms are their `d = 2` abbreviations).  `NVWindow` is the non-vanishing hypothesis of
the general measure theorem `measure_of_content_decay_nv` (module `ContentDecay`).
-/
set_option maxHeartbeats 1200000
namespace CatalanCore.Uniform
open Real Filter

/-- The non-vanishing window (row M01): for every large `q`, every `p` with
`|const - p/q| ≤ q ^ (-μ)` has an admissible member of scale in `[a log q, b log q]` that does
not vanish at `p/q`.  (Lower end `≤`; closeness `≤` rather than `<` so that the strict
conclusion of the measure theorem is the exact negation.) -/
def NVWindow (Fam : PolyFamily) (scale : Fam.ι → ℕ) (μ a b : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, |Fam.const - (p : ℝ) / q| ≤ (q : ℝ) ^ (-μ) →
    ∃ n, Fam.Adm n ∧ a * Real.log (q : ℝ) ≤ (scale n : ℝ) ∧
      (scale n : ℝ) ≤ b * Real.log (q : ℝ) ∧ Fam.evalQ n ((p : ℚ) / q) ≠ 0

/-- The window is monotone in the closeness hypothesis: a window at `μ` gives one at `μ' ≥ μ`. -/
theorem NVWindow.mono_mu {Fam : PolyFamily} {scale : Fam.ι → ℕ} {μ μ' a b : ℝ}
    (h : NVWindow Fam scale μ a b) (hμ : μ ≤ μ') : NVWindow Fam scale μ' a b := by
  filter_upwards [h, eventually_ge_atTop 1] with q hq hq1 p hp
  apply hq p
  refine hp.trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) (by linarith)

/-- NV0 adapter: the per-scale non-vanishing property `HasNV0` (at every large integer scale and
every rational) gives the window, for any `0 < a < b` and any `μ`. -/
theorem NVWindow.of_nv0 {Fam : PolyFamily} {scale : Fam.ι → ℕ} (h : HasNV0 Fam scale)
    {μ a b : ℝ} (ha : 0 < a) (hab : a < b) : NVWindow Fam scale μ a b := by
  obtain ⟨R0, hR⟩ := h
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (max (((R0 : ℝ) + 1) / a) (1 / (b - a))))]
    with q hL p _
  have hL1 : ((R0 : ℝ) + 1) / a < Real.log (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL
  have hL2 : 1 / (b - a) < Real.log (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL
  have hL0 : 0 < Real.log (q : ℝ) := lt_trans (one_div_pos.mpr hba) hL2
  have hrlo : a * Real.log (q : ℝ) ≤ (⌈a * Real.log (q : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hrhi : (⌈a * Real.log (q : ℝ)⌉₊ : ℝ) < a * Real.log (q : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hR0 : R0 ≤ ⌈a * Real.log (q : ℝ)⌉₊ := by
    have h1 := (div_lt_iff₀ ha).mp hL1
    have : (R0 : ℝ) ≤ (⌈a * Real.log (q : ℝ)⌉₊ : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨n, hn, hnr, hne⟩ := hR _ hR0 ((p : ℚ) / q)
  refine ⟨n, hn, ?_, ?_, hne⟩
  · rw [hnr]; exact hrlo
  · rw [hnr]
    have h2 := (div_lt_iff₀ hba).mp hL2
    nlinarith

end CatalanCore.Uniform
