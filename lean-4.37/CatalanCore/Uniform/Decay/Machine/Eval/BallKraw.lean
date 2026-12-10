module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedInv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

/-!
# DF05 proof wave, group B: the abstract one-variable Krawczyk contraction on a disc

Curve-free. `krawczyk_disc` is the whole analytic content of `krawczykDisc_sound` (PERIOD-SPEC §3.4, T10a):
a function `f : ℂ → ℂ` with derivative `f'`, a centre value ball `a ∋ f(c)`, an inverse ball `di ∋ f'(c)⁻¹`,
a derivative ball `Dy ∋ f'(η)` for all `η` in the disc `D`, and the computed checks "`K ⊆ D`" and
"`|1 - Dy/d| < 1`" give a unique zero `r` of `f` in `D`, every zero is simple, and the explicit error bound
`|y - r| ≤ |f y| · M / (1 - q)` holds on `D` (the bound used for the continuity of the root in a parameter).
-/

namespace CatalanCore.Uniform.Decay.Machine.Eval

open FBall

/-- `1 - Dy · di`. -/
def krW (S : ℕ) (Dy di : FBall) : FBall := FBall.sub (FBall.one S) (FBall.mul S Dy di)

/-- The Krawczyk image `c - a · di + w · (D - c)` of the disc `D` (centre `c`). -/
def krK (S : ℕ) (a Dy di D : FBall) : FBall :=
  let c : FBall := ⟨D.re, D.im, 0⟩
  FBall.add (FBall.sub c (FBall.mul S a di)) (FBall.mul S (krW S Dy di) (FBall.sub D c))

theorem norm_le_l1_add {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (h : b.Contains S z) :
    ‖z‖ ≤ ((b.l1 + b.rad : ℕ) : ℝ) / S := by
  have h1 := norm_cen_le hS b
  have h2 : ‖z‖ ≤ ‖z - b.cen S‖ + ‖b.cen S‖ := by
    have := norm_add_le (z - b.cen S) (b.cen S)
    simpa using this
  unfold Contains at h
  push_cast
  rw [add_div]
  linarith

/-- A ball with centre `0` contains every point of norm at most its radius. -/
theorem contains_of_norm_le {S : ℕ} {b : FBall} (hre : b.re = 0) (him : b.im = 0) {z : ℂ}
    (h : ‖z‖ ≤ (b.rad : ℝ) / S) : b.Contains S z := by
  have e : b.cen S = 0 := by apply Complex.ext <;> simp [cen, hre, him]
  unfold Contains
  rw [e, sub_zero]
  exact h

/-- `D ⊆ D'` (sufficient, the computed check) transfers membership. -/
theorem contains_of_subset {S : ℕ} (hS : 0 < S) {K D : FBall} {z : ℂ} (hz : K.Contains S z)
    (h : (K.re - D.re).natAbs + (K.im - D.im).natAbs + K.rad ≤ D.rad) : D.Contains S z := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold Contains at hz ⊢
  have e : z - D.cen S = (z - K.cen S) + (K.cen S - D.cen S) := by ring
  have hc : ‖K.cen S - D.cen S‖ ≤ (((K.re - D.re).natAbs + (K.im - D.im).natAbs : ℕ) : ℝ) / S := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, cen_re, cen_im]
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hS', ← add_div]
    push_cast
    rw [natAbs_cast, natAbs_cast]
    simp
  have hh : ((((K.re - D.re).natAbs + (K.im - D.im).natAbs + K.rad : ℕ)) : ℝ) ≤ D.rad := by
    exact_mod_cast h
  push_cast at hh hc
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : ((K.rad : ℝ) + ((K.re - D.re).natAbs + (K.im - D.im).natAbs : ℝ)) / S ≤ (D.rad : ℝ) / S := by
    gcongr; linarith
  rw [add_div] at this
  linarith

/-- The abstract Krawczyk contraction on a disc. -/
theorem krawczyk_disc {S : ℕ} (hS : 0 < S) {f f' : ℂ → ℂ} (hd : ∀ y, HasDerivAt f (f' y) y)
    {D a Dy di : FBall} (ha : a.Contains S (f (D.cen S)))
    (hd0 : f' (D.cen S) ≠ 0) (hdi : di.Contains S (f' (D.cen S))⁻¹)
    (hDy : ∀ η, D.Contains S η → Dy.Contains S (f' η))
    (hK : ((krK S a Dy di D).re - D.re).natAbs + ((krK S a Dy di D).im - D.im).natAbs +
      (krK S a Dy di D).rad ≤ D.rad)
    (hw : (krW S Dy di).l1 + (krW S Dy di).rad < S) :
    ∃ r, D.Contains S r ∧ f r = 0 ∧ (∀ y, D.Contains S y → f y = 0 → y = r) ∧
      (∀ y, D.Contains S y → f y = 0 → f' y ≠ 0) ∧
      ∀ y, D.Contains S y → ‖y - r‖ ≤ ‖f y‖ *
        ((((di.l1 + di.rad : ℕ) : ℝ) / S) / (1 - (((krW S Dy di).l1 + (krW S Dy di).rad : ℕ) : ℝ) / S)) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  set c₀ : ℂ := D.cen S with hc₀
  set d : ℂ := f' c₀ with hd'
  set q : ℝ := (((krW S Dy di).l1 + (krW S Dy di).rad : ℕ) : ℝ) / S with hq
  set M : ℝ := (((di.l1 + di.rad : ℕ) : ℝ)) / S with hM
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hS']; exact_mod_cast hw
  have hM0 : 0 ≤ M := by positivity
  let T : ℂ → ℂ := fun y => y - f y / d
  have hT : ∀ y, HasDerivAt T (1 - f' y / d) y := fun y =>
    (hasDerivAt_id y).sub ((hd y).div_const d)
  have hdinv : ‖d⁻¹‖ ≤ M := norm_le_l1_add hS hdi
  -- the derivative of `T` is small on `D`
  have hder : ∀ η, D.Contains S η → ‖1 - f' η / d‖ ≤ q := by
    intro η hη
    have h1 : (krW S Dy di).Contains S (1 - f' η * d⁻¹) :=
      sub_sound (one_sound hS) (mul_sound hS (hDy η hη) hdi)
    have := norm_le_l1_add hS h1
    rw [div_eq_mul_inv]
    exact this
  have hconv : Convex ℝ (Metric.closedBall c₀ ((D.rad : ℝ) / S)) := convex_closedBall _ _
  have hmemB : ∀ y, D.Contains S y ↔ y ∈ Metric.closedBall c₀ ((D.rad : ℝ) / S) := by
    intro y; rw [Metric.mem_closedBall, dist_eq_norm]; rfl
  -- contraction
  have hcontr : ∀ y y', D.Contains S y → D.Contains S y' → ‖T y - T y'‖ ≤ q * ‖y - y'‖ := by
    intro y y' hy hy'
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := T) (f' := fun η => 1 - f' η / d)
      (s := Metric.closedBall c₀ ((D.rad : ℝ) / S)) (fun η _ => (hT η).hasDerivWithinAt)
      (fun η hη => hder η ((hmemB η).2 hη)) hconv ((hmemB y').1 hy') ((hmemB y).1 hy)
  -- `T` maps `D` into `D`
  have hmaps : ∀ y, D.Contains S y → D.Contains S (T y) := by
    intro y hy
    have hc0mem : D.Contains S c₀ := contains_cen hS D
    have hTc : (FBall.sub (⟨D.re, D.im, 0⟩ : FBall) (FBall.mul S a di)).Contains S (T c₀) := by
      have := sub_sound (contains_cen hS (⟨D.re, D.im, 0⟩ : FBall)) (mul_sound hS ha hdi)
      have e : T c₀ = c₀ - f c₀ * d⁻¹ := by simp only [T, div_eq_mul_inv]
      rw [e]
      exact this
    have hdiff : ‖T y - T c₀‖ ≤ q * ((D.rad : ℝ) / S) := by
      refine (hcontr y c₀ hy hc0mem).trans ?_
      have : ‖y - c₀‖ ≤ (D.rad : ℝ) / S := hy
      exact mul_le_mul_of_nonneg_left this hq0
    have hprod : (FBall.mul S (krW S Dy di) (FBall.sub D ⟨D.re, D.im, 0⟩)).Contains S (T y - T c₀) := by
      have hre : (FBall.mul S (krW S Dy di) (FBall.sub D ⟨D.re, D.im, 0⟩)).re = 0 := by
        simp [FBall.mul, FBall.sub, FBall.add, FBall.neg]
      have him : (FBall.mul S (krW S Dy di) (FBall.sub D ⟨D.re, D.im, 0⟩)).im = 0 := by
        simp [FBall.mul, FBall.sub, FBall.add, FBall.neg]
      refine contains_of_norm_le hre him (hdiff.trans ?_)
      have hl1 : (FBall.sub D ⟨D.re, D.im, 0⟩).l1 = 0 := by
        simp [FBall.l1, FBall.sub, FBall.add, FBall.neg]
      have hrad : (FBall.sub D ⟨D.re, D.im, 0⟩).rad = D.rad := by
        simp [FBall.sub, FBall.add, FBall.neg]
      have hcd := ceilDiv_ge ((krW S Dy di).l1 * (FBall.sub D ⟨D.re, D.im, 0⟩).rad +
        (FBall.sub D ⟨D.re, D.im, 0⟩).l1 * (krW S Dy di).rad +
        (krW S Dy di).rad * (FBall.sub D ⟨D.re, D.im, 0⟩).rad) hS
      rw [hl1, hrad] at hcd
      simp only [FBall.mul, hrad, hl1]
      push_cast at hcd ⊢
      have e1 : q * ((D.rad : ℝ) / S) = (((krW S Dy di).l1 * D.rad + 0 * (krW S Dy di).rad +
          (krW S Dy di).rad * D.rad : ℝ) / S) / S := by
        rw [hq]; push_cast; field_simp; ring
      rw [e1]
      have : (((krW S Dy di).l1 * D.rad + 0 * (krW S Dy di).rad + (krW S Dy di).rad * D.rad : ℝ) / S) / S ≤
          ((ceilDiv ((krW S Dy di).l1 * D.rad + 0 * (krW S Dy di).rad + (krW S Dy di).rad * D.rad) S : ℕ) : ℝ) / S := by
        gcongr
      refine this.trans ?_
      rw [add_div]
      have : (0 : ℝ) ≤ 2 / S := by positivity
      linarith
    have hKc : (krK S a Dy di D).Contains S (T y) := by
      have := add_sound hTc hprod
      have e : T c₀ + (T y - T c₀) = T y := by ring
      rw [e] at this
      exact this
    exact contains_of_subset hS hKc hK
  -- Banach
  let B : Set ℂ := Metric.closedBall c₀ ((D.rad : ℝ) / S)
  have : CompleteSpace B := (Metric.isClosed_closedBall (x := c₀) (ε := (D.rad : ℝ) / S)).completeSpace_coe
  let g : B → B := fun y => ⟨T y, (hmemB _).1 (hmaps y.1 ((hmemB _).2 y.2))⟩
  have hg : ContractingWith q.toNNReal g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal q hq0]; simpa using hq1
    · rw [Real.coe_toNNReal q hq0]
      simp only [Subtype.dist_eq, dist_eq_norm, g]
      exact hcontr _ _ ((hmemB _).2 x.2) ((hmemB _).2 y.2)
  have : Nonempty B := ⟨⟨c₀, Metric.mem_closedBall_self (by positivity)⟩⟩
  set r : B := ContractingWith.fixedPoint g hg with hr
  have hfix : g r = r := ContractingWith.fixedPoint_isFixedPt (f := g) hg
  have hTr : T r.1 = r.1 := congrArg Subtype.val hfix
  have hrD : D.Contains S r.1 := (hmemB _).2 r.2
  have hdne : d ≠ 0 := hd0
  have hfr : f r.1 = 0 := by
    have : r.1 - f r.1 / d = r.1 := hTr
    have h2 : f r.1 / d = 0 := sub_eq_self.1 this
    rcases div_eq_zero_iff.1 h2 with h | h
    · exact h
    · exact absurd h hdne
  have hroot : ∀ y, D.Contains S y → f y = 0 → y = r.1 := by
    intro y hy hfy
    have hTy : T y = y := by simp [T, hfy]
    have h1 := hcontr y r.1 hy hrD
    rw [hTy, hTr] at h1
    by_contra hne
    have hpos : 0 < ‖y - r.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  refine ⟨r.1, hrD, hfr, hroot, ?_, ?_⟩
  · intro y hy hfy hf'
    have := hder y hy
    rw [hf', zero_div, sub_zero, norm_one] at this
    linarith
  · intro y hy
    have h1 : ‖y - r.1‖ ≤ ‖y - T y‖ + ‖T y - T r.1‖ := by
      have := norm_add_le (y - T y) (T y - T r.1)
      have e : y - T y + (T y - T r.1) = y - r.1 := by rw [hTr]; ring
      rwa [e] at this
    have h2 := hcontr y r.1 hy hrD
    have h3 : ‖y - T y‖ ≤ ‖f y‖ * M := by
      have e : y - T y = f y * d⁻¹ := by simp only [T, div_eq_mul_inv]; ring
      rw [e, norm_mul]
      exact mul_le_mul_of_nonneg_left hdinv (norm_nonneg _)
    have h1q : 0 < 1 - q := by linarith
    rw [← mul_div_assoc, le_div_iff₀ h1q]
    nlinarith

/-- The root of a family is continuous where the family is, given the uniform error bound. -/
theorem root_continuousOn {X : Type*} [TopologicalSpace X] {U : Set X} {F : X → ℂ → ℂ} {r : X → ℂ}
    {C : ℝ} {P : ℂ → Prop} (hcont : ∀ y, ContinuousOn (fun x => F x y) U)
    (hr : ∀ x ∈ U, F x (r x) = 0) (hrP : ∀ x ∈ U, P (r x))
    (hb : ∀ x ∈ U, ∀ y, P y → ‖y - r x‖ ≤ ‖F x y‖ * C) : ContinuousOn r U := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h0 : Filter.Tendsto (fun x => ‖F x (r x₀)‖ * C) (nhdsWithin x₀ U) (nhds 0) := by
    have := ((hcont (r x₀) x₀ hx₀).norm).mul_const C
    simpa [ContinuousWithinAt, hr x₀ hx₀] using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun x => dist_nonneg) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [dist_eq_norm, norm_sub_rev]
  exact hb x hx (r x₀) (hrP x₀ hx₀)

end CatalanCore.Uniform.Decay.Machine.Eval

#print axioms CatalanCore.Uniform.Decay.Machine.Eval.krawczyk_disc
#print axioms CatalanCore.Uniform.Decay.Machine.Eval.root_continuousOn
