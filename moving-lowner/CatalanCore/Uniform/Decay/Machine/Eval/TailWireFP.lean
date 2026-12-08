module

public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurent

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G1-wire, part B: end constants of the chart primitives

`primitiveOf_of_hasDeriv`: a function `G` continuous on `(0, 1]` whose derivative on `(0, 1)` is a represented
`g` (`ord ≥ 0`) is a `PrimitiveOf` with the end constant ball `endConst` computed from the ball of `G 1` (the
tube fold's `F'(t₁)`, `F(t₁)`):
`G - (formal primitive) → G 1 - (formal primitive)(1) - ∫_0^1 (g - explicit part)` as `ρ → 0⁺`, and the last
integral is at most `rem/(ord+1)`.

Inputs of g1 used under their final names: `LogLaurent.primitiveFormal_enc`, `LogLaurent.valueAtOne_contains`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset
open LogLaurent

/-- A ball around `0` of radius `⌈S q⌉/S` contains every `w` with `‖w‖ ≤ q`. -/
theorem ball0_contains {S : ℕ} (hS : 0 < S) {q : ℚ} {w : ℂ} (hw : ‖w‖ ≤ (q : ℝ)) :
    (⟨0, 0, ⌈(S : ℚ) * q⌉₊⟩ : FBall).Contains S w := by
  have hc : (⟨0, 0, ⌈(S : ℚ) * q⌉₊⟩ : FBall).cen S = 0 := by
    apply Complex.ext <;> simp [FBall.cen]
  unfold FBall.Contains
  rw [hc, sub_zero]
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine hw.trans ?_
  rw [le_div_iff₀ hS']
  have h2 : ((S : ℚ) * q : ℚ) ≤ (⌈(S : ℚ) * q⌉₊ : ℚ) := Nat.le_ceil _
  have h3 : ((S : ℝ) * (q : ℝ)) ≤ ((⌈(S : ℚ) * q⌉₊ : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-- The end constant ball of a primitive `G` of a germ `A`, from the ball `G1` of `G 1`. -/
def LogLaurent.endConst (S : ℕ) (A : LogLaurent) (G1 : FBall) : FBall :=
  FBall.add (FBall.sub G1 A.primitiveFormal.valueAtOne)
    ⟨0, 0, ⌈(S : ℚ) * (A.rem / ((A.ord + 1 : ℤ) : ℚ))⌉₊⟩

theorem primitiveOf_of_hasDeriv {S : ℕ} (hS : 0 < S) {A : LogLaurent} {g G : ℝ → ℂ} {a : ℕ → ℕ → ℂ}
    (hA : A.RepresentsBy S a g) (hord : 0 ≤ A.ord) (hGc : ContinuousOn G (Set.Ioc 0 1))
    (hG' : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (g ρ) ρ) {G1 : FBall} (hG1 : G1.Contains S (G 1)) :
    A.PrimitiveOf S g G (A.endConst S G1) := by
  obtain ⟨hEnc, hrem, hgc, hgb⟩ := hA
  refine ⟨hGc, hG', a, ⟨hEnc, hrem, hgc, hgb⟩, ?_⟩
  set P : ℝ → ℂ := A.primitiveFormal.evalAt (A.primCoeff a) with hP
  have hPd : ∀ ρ : ℝ, 0 < ρ → HasDerivAt P (A.evalAt a ρ) ρ :=
    fun ρ hρ => hasDerivAt_primitive_evalAt A a hρ
  have hEd : ∀ ρ : ℝ, 0 < ρ → HasDerivAt (A.evalAt a) (A.derivExplicit.evalAt (A.derivCoeff a) ρ) ρ :=
    fun ρ hρ => hasDerivAt_evalAt A a hρ
  let r : ℝ → ℂ := fun ρ => g ρ - A.evalAt a ρ
  let H : ℝ → ℂ := fun ρ => G ρ - P ρ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.ord = n := ⟨A.ord.toNat, (Int.toNat_of_nonneg hord).symm⟩
  have hremR : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hrem
  have hrb : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖r ρ‖ ≤ (A.rem : ℝ) * ρ ^ n := by
    intro ρ hρ
    have := hgb ρ hρ
    rw [hn, zpow_natCast] at this
    exact this
  have hrc : ContinuousOn r (Set.Ioc 0 1) := by
    refine hgc.sub ?_
    intro ρ hρ
    exact (hEd ρ hρ.1).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P (Set.Ioc 0 1) := fun ρ hρ => (hPd ρ hρ.1).continuousAt.continuousWithinAt
  have hHc : ContinuousOn H (Set.Ioc 0 1) := hGc.sub hPc
  have hrb1 : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖r ρ‖ ≤ (A.rem : ℝ) := by
    intro ρ hρ
    refine (hrb ρ hρ).trans ?_
    have : ρ ^ n ≤ 1 := pow_le_one₀ hρ.1.le hρ.2
    nlinarith
  have hrint : IntegrableOn r (Set.Ioc 0 1) := by
    refine Integrable.mono' (g := fun _ => (A.rem : ℝ)) ?_ (hrc.aestronglyMeasurable measurableSet_Ioc) ?_
    · exact integrableOn_const (by simp)
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hrb1)
  -- the limit
  set I : ℂ := ∫ u in Set.Ioc (0 : ℝ) 1, r u with hI
  have hHeq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, H ρ = H 1 - ∫ u in Set.Ioc ρ 1, r u := by
    intro ρ hρ
    have hsub : Set.Icc ρ 1 ⊆ Set.Ioc 0 1 := fun u hu => ⟨lt_of_lt_of_le hρ.1 hu.1, hu.2⟩
    have hcont : ContinuousOn H (Set.Icc ρ 1) := hHc.mono hsub
    have hder : ∀ u ∈ Set.Ioo ρ 1, HasDerivAt H (r u) u := fun u hu =>
      (hG' u ⟨lt_trans hρ.1 hu.1, hu.2⟩).sub (hPd u (lt_trans hρ.1 hu.1))
    have hint : IntervalIntegrable r volume ρ 1 :=
      (hrc.mono hsub).intervalIntegrable_of_Icc hρ.2.le
    have := integral_eq_sub_of_hasDerivAt_of_le hρ.2.le hcont hder hint
    rw [integral_of_le hρ.2.le] at this
    rw [this]; ring
  have hsplit : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, I - ∫ u in Set.Ioc ρ 1, r u = ∫ u in Set.Ioc (0 : ℝ) ρ, r u := by
    intro ρ hρ
    have hu : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 ρ ∪ Set.Ioc ρ 1 := (Set.Ioc_union_Ioc_eq_Ioc hρ.1.le hρ.2.le).symm
    have hd : Disjoint (Set.Ioc (0 : ℝ) ρ) (Set.Ioc ρ 1) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have h1 : IntegrableOn r (Set.Ioc (0 : ℝ) ρ) := hrint.mono_set (Set.Ioc_subset_Ioc_right hρ.2.le)
    have h2 : IntegrableOn r (Set.Ioc ρ 1) := hrint.mono_set (Set.Ioc_subset_Ioc_left hρ.1.le)
    rw [hI, hu, setIntegral_union hd measurableSet_Ioc h1 h2]
    ring
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 (H 1 - I)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (g := fun ρ : ℝ => (A.rem : ℝ) * ρ) ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
      rw [hHeq ρ hρ]
      have e : H 1 - (∫ u in Set.Ioc ρ 1, r u) - (H 1 - I) = ∫ u in Set.Ioc (0 : ℝ) ρ, r u := by
        rw [← hsplit ρ hρ]; ring
      rw [e]
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) ρ)
        (f := r) (C := (A.rem : ℝ)) (by simp) (fun u hu => hrb1 u ⟨hu.1, hu.2.trans hρ.2.le⟩)
      simpa [mul_comm, Real.volume_Ioc, hρ.1.le] using this
    · have : Tendsto (fun ρ : ℝ => (A.rem : ℝ) * ρ) (𝓝 0) (𝓝 ((A.rem : ℝ) * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  -- the ball
  refine ⟨H 1 - I, ?_, hlim⟩
  have hv1 := valueAtOne_contains (primitiveFormal_enc hS hEnc)
  have hs : (FBall.sub G1 A.primitiveFormal.valueAtOne).Contains S (G 1 - P 1) :=
    FBall.sub_sound hG1 hv1
  have hbound : ‖-I‖ ≤ ((A.rem / ((A.ord + 1 : ℤ) : ℚ) : ℚ) : ℝ) := by
    rw [norm_neg, hI]
    have hint2 : ‖∫ u in Set.Ioc (0 : ℝ) 1, r u‖ ≤ ∫ u in Set.Ioc (0 : ℝ) 1, (A.rem : ℝ) * u ^ n := by
      refine norm_integral_le_of_norm_le ?_ ?_
      · exact (Continuous.integrableOn_Ioc (by fun_prop))
      · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hrb)
    refine hint2.trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, integral_pow]
    rw [hn]
    push_cast
    simp
    ring
  have hb0 := ball0_contains hS (q := A.rem / ((A.ord + 1 : ℤ) : ℚ)) (w := -I) hbound
  have := FBall.add_sound hs hb0
  have e : G 1 - P 1 + -I = H 1 - I := by simp only [H]; ring
  rw [e] at this
  exact this


end CatalanCore.Uniform.Decay.Machine.Eval
