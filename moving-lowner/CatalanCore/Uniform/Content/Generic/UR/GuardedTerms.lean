module

public import CatalanCore.Uniform.Content.Generic.UR.RootOperator
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationCells

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open MeasureTheory Set
open scoped Interval

theorem RootFraction.toRat_add (a b : RootFraction)
    (ha : a.den ≠ 0) (hb : b.den ≠ 0) :
    (a.add b).toRat = a.toRat + b.toRat :=
  (Rat.divInt_add_divInt a.num b.num ha hb).symm

theorem RootFraction.toRat_mul (a b : RootFraction) :
    (a.mul b).toRat = a.toRat * b.toRat :=
  (Rat.divInt_mul_divInt a.num b.num).symm

theorem RootFraction.toRat_reduced (a : RootFraction) (ha : 0 < a.den) :
    a.reduced.toRat = a.toRat := by
  let g : ℤ := Int.gcd a.num a.den
  have hg : g ≠ 0 := by
    change ((Int.gcd a.num a.den : ℕ) : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_right a.num ha.ne').ne'
  have hn : a.num / g * g = a.num := Int.ediv_mul_cancel (Int.gcd_dvd_left a.num a.den)
  have hd : a.den / g * g = a.den := Int.ediv_mul_cancel (Int.gcd_dvd_right a.num a.den)
  simp only [RootFraction.reduced, if_neg ha.ne', if_neg (not_lt.mpr ha.le)]
  change Rat.divInt (a.num / g) (a.den / g) = Rat.divInt a.num a.den
  rw [← Rat.divInt_mul_right (n := a.num / g) (d := a.den / g) hg, hn, hd]

theorem RootFraction.toRat_lt (a b : RootFraction) (ha : 0 < a.den) (hb : 0 < b.den) :
    a.lt b = true ↔ a.toRat < b.toRat := by
  simp only [RootFraction.lt, decide_eq_true_eq, RootFraction.toRat, Rat.divInt_eq_div]
  have ha' : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  have hb' : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast hb
  rw [div_lt_div_iff₀ ha' hb']
  norm_cast

theorem RootFraction.toRat_sumRaw (xs : List RootFraction)
    (hxs : ∀ x ∈ xs, 0 < x.den) :
    (RootFraction.sumRaw xs).toRat = (xs.map RootFraction.toRat).sum := by
  have hCommon (ys : List RootFraction) (seed : ℕ) (hs : 0 < seed)
      (hy : ∀ y ∈ ys, 0 < y.den) :
      let d := ys.foldl (fun d x => d.lcm x.den.natAbs) seed
      0 < d ∧ seed ∣ d ∧ ∀ y ∈ ys, y.den.natAbs ∣ d := by
    induction ys generalizing seed with
    | nil => simp [hs]
    | cons y ys ih =>
      let next := seed.lcm y.den.natAbs
      have hn : 0 < next := Nat.lcm_pos hs (Int.natAbs_pos.mpr (hy y (by simp)).ne')
      obtain ⟨hp, hb, hd⟩ := ih next hn (fun x hx => hy x (by simp [hx]))
      refine ⟨hp, (Nat.dvd_lcm_left _ _).trans hb, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Nat.dvd_lcm_right _ _).trans hb
      · exact hd x hx
  let d := xs.foldl (fun d x => d.lcm x.den.natAbs) (1 : ℕ)
  have hD := hCommon xs 1 (by decide) hxs
  change 0 < d ∧ 1 ∣ d ∧ (∀ x ∈ xs, x.den.natAbs ∣ d) at hD
  have hd : 0 < (d : ℤ) := by exact_mod_cast hD.1
  let numerator (x : RootFraction) := x.num * ((d : ℤ) / x.den)
  have hOne (x : RootFraction) (hx : x.den.natAbs ∣ d) (hp : 0 < x.den) :
      Rat.divInt (numerator x) (d : ℤ) = x.toRat := by
    have hdvd : x.den ∣ (d : ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hx)
    let q := (d : ℤ) / x.den
    have hq : q * x.den = (d : ℤ) := Int.ediv_mul_cancel hdvd
    have hq0 : q ≠ 0 := by
      intro h
      exact hd.ne' (by simpa only [h, zero_mul] using hq.symm)
    change Rat.divInt (x.num * q) (d : ℤ) = Rat.divInt x.num x.den
    calc
      _ = Rat.divInt (x.num * q) (x.den * q) := by rw [mul_comm x.den q, hq]
      _ = _ := Rat.divInt_mul_right hq0
  have hSum (ys : List RootFraction) (a : ℤ)
      (hy : ∀ y ∈ ys, y.den.natAbs ∣ d ∧ 0 < y.den) :
      Rat.divInt (ys.foldl (fun n x => n + numerator x) a) (d : ℤ) =
        Rat.divInt a (d : ℤ) + (ys.map RootFraction.toRat).sum := by
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (fun x hx => hy x (by simp [hx])), Rat.add_divInt, add_assoc,
        hOne y (hy y (by simp)).1 (hy y (by simp)).2]
  change (⟨xs.foldl (fun n x => n + numerator x) 0, d⟩ : RootFraction).reduced.toRat = _
  rw [RootFraction.toRat_reduced _ hd]
  change Rat.divInt (xs.foldl (fun n x => n + numerator x) 0) (d : ℤ) = _
  simpa using hSum xs 0 (fun x hx => ⟨hD.2.2 x hx, hxs x hx⟩)

theorem RootIntInterval.restrict_bounds (i : RootIntInterval) (g : RootIntAtom)
    (hL : 0 < i.lower.den) (hR : 0 < i.upper.den) :
    let t := i.restrict g
    0 < t.lower.den ∧ 0 < t.upper.den ∧
      (t.live = true → i.live = true ∧
        i.lower.toRat ≤ t.lower.toRat ∧ t.upper.toRat ≤ i.upper.toRat) := by
  have hmono (l r : RootFraction) (hl : 0 < l.den) (hr : 0 < r.den)
      (hl' : i.lower.toRat ≤ l.toRat) (hr' : r.toRat ≤ i.upper.toRat) :
      l.lt r = true →
        i.live = true ∧ i.lower.toRat ≤ l.toRat ∧ r.toRat ≤ i.upper.toRat := by
    intro h
    have h' := (RootFraction.toRat_lt l r hl hr).mp h
    exact ⟨(RootFraction.toRat_lt _ _ hL hR).mpr
      (hl'.trans_lt (h'.trans_le hr')), hl', hr'⟩
  change _ ∧ _ ∧ _
  by_cases hp : 0 < g.slope
  · let root : RootFraction := ⟨-g.intercept, g.slope⟩
    have hroot : 0 < root.den := hp
    by_cases h : i.lower.lt root = true
    · have hle := (RootFraction.toRat_lt i.lower root hL hroot).mp h
      simp only [RootIntInterval.restrict, if_pos hp]
      change (0 < (if i.lower.lt root then { i with lower := root } else i).lower.den ∧
        0 < (if i.lower.lt root then { i with lower := root } else i).upper.den ∧ _)
      rw [if_pos h]
      exact ⟨hroot, hR, hmono root i.upper hroot hR hle.le le_rfl⟩
    · simpa [RootIntInterval.restrict, hp, root, h] using
        (show 0 < i.lower.den ∧ 0 < i.upper.den ∧
          (i.live = true → i.live = true ∧
            i.lower.toRat ≤ i.lower.toRat ∧ i.upper.toRat ≤ i.upper.toRat) from
          ⟨hL, hR, fun h => ⟨h, le_rfl, le_rfl⟩⟩)
  · by_cases hn : g.slope < 0
    · let root : RootFraction := ⟨g.intercept, -g.slope⟩
      have hroot : 0 < root.den := neg_pos.mpr hn
      by_cases h : root.lt i.upper = true
      · have hle := (RootFraction.toRat_lt root i.upper hroot hR).mp h
        simp only [RootIntInterval.restrict, if_neg hp, if_pos hn]
        change (0 < (if root.lt i.upper then { i with upper := root } else i).lower.den ∧
          0 < (if root.lt i.upper then { i with upper := root } else i).upper.den ∧ _)
        rw [if_pos h]
        exact ⟨hL, hroot, hmono i.lower root hL hroot le_rfl hle.le⟩
      · simpa [RootIntInterval.restrict, hp, hn, root, h] using
          (show 0 < i.lower.den ∧ 0 < i.upper.den ∧
            (i.live = true → i.live = true ∧
              i.lower.toRat ≤ i.lower.toRat ∧ i.upper.toRat ≤ i.upper.toRat) from
            ⟨hL, hR, fun h => ⟨h, le_rfl, le_rfl⟩⟩)
    · simp only [RootIntInterval.restrict, if_neg hp, if_neg hn]
      split
      · refine ⟨hL, hL, ?_⟩
        intro he
        change i.lower.lt i.lower = true at he
        simp [RootFraction.lt] at he
      · exact ⟨hL, hR, fun h => ⟨h, le_rfl, le_rfl⟩⟩

/-- The interior of a nonconstant guard is strict on either side of its root.
An identically zero guard retains its declared tie rule. -/
def RootIntAtom.interior (g : RootIntAtom) (u : ℝ) : Prop :=
  0 < (g.slope : ℝ) * u + (g.intercept : ℝ) ∨
    g.slope = 0 ∧ g.intercept = 0 ∧ g.strict = false

theorem RootIntInterval.restrict_mem_iff (i : RootIntInterval) (g : RootIntAtom)
    (hL : 0 < i.lower.den) (hR : 0 < i.upper.den) (u : ℝ) :
    let t := i.restrict g
    (u ∈ Ioo (t.lower.toRat : ℝ) (t.upper.toRat : ℝ)) ↔
      u ∈ Ioo (i.lower.toRat : ℝ) (i.upper.toRat : ℝ) ∧ g.interior u := by
  change (((i.restrict g).lower.toRat : ℝ) < u ∧ u < ((i.restrict g).upper.toRat : ℝ)) ↔
    (((i.lower.toRat : ℝ) < u ∧ u < (i.upper.toRat : ℝ)) ∧ g.interior u)
  by_cases hp : 0 < g.slope
  · let root : RootFraction := ⟨-g.intercept, g.slope⟩
    have hrd : 0 < root.den := hp
    have hs : (0 : ℝ) < g.slope := by exact_mod_cast hp
    have hGuard : g.interior u ↔ (root.toRat : ℝ) < u := by
      simp only [RootIntAtom.interior, hp.ne', false_and, or_false]
      change _ ↔ ((Rat.divInt (-g.intercept) g.slope : ℚ) : ℝ) < u
      rw [Rat.cast_divInt, Int.cast_neg, div_lt_iff₀ hs]
      constructor <;> intro h <;> linarith only [h]
    simp only [RootIntInterval.restrict, ite_eq_left hp, hGuard]
    by_cases h : i.lower.lt root = true
    · have hOld : (i.lower.toRat : ℝ) < (root.toRat : ℝ) :=
        Rat.cast_lt.mpr ((RootFraction.toRat_lt _ _ hL hrd).mp h)
      rw [ite_eq_left h]
      exact ⟨fun h => ⟨⟨hOld.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    · have hOld : (root.toRat : ℝ) ≤ (i.lower.toRat : ℝ) :=
        Rat.cast_le.mpr (le_of_not_gt (fun hh => h ((RootFraction.toRat_lt _ _ hL hrd).mpr hh)))
      rw [ite_eq_right h]
      exact ⟨fun h => ⟨h, hOld.trans_lt h.1⟩, And.left⟩
  · by_cases hn : g.slope < 0
    · let root : RootFraction := ⟨g.intercept, -g.slope⟩
      have hrd : 0 < root.den := neg_pos.mpr hn
      have hs : (0 : ℝ) < -(g.slope : ℝ) := by exact_mod_cast hrd
      have hn0 : g.slope ≠ 0 := hn.ne
      have hGuard : g.interior u ↔ u < (root.toRat : ℝ) := by
        simp only [RootIntAtom.interior, hn0, false_and, or_false]
        change _ ↔ u < ((Rat.divInt g.intercept (-g.slope) : ℚ) : ℝ)
        rw [Rat.cast_divInt, Int.cast_neg, lt_div_iff₀ hs]
        constructor <;> intro h <;> linarith only [h]
      simp only [RootIntInterval.restrict, ite_eq_right hp, ite_eq_left hn, hGuard]
      by_cases h : root.lt i.upper = true
      · have hOld : (root.toRat : ℝ) < (i.upper.toRat : ℝ) :=
          Rat.cast_lt.mpr ((RootFraction.toRat_lt _ _ hrd hR).mp h)
        rw [ite_eq_left h]
        exact ⟨fun h => ⟨⟨h.1, h.2.trans hOld⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      · have hOld : (i.upper.toRat : ℝ) ≤ (root.toRat : ℝ) :=
          Rat.cast_le.mpr (le_of_not_gt (fun hh => h ((RootFraction.toRat_lt _ _ hrd hR).mpr hh)))
        rw [ite_eq_right h]
        exact ⟨fun h => ⟨h, h.2.trans_le hOld⟩, And.left⟩
    · have hz : g.slope = 0 := by omega
      let rejects := decide (g.intercept < 0) || (g.strict && decide (g.intercept = 0))
      have hGuard : g.interior u ↔ rejects ≠ true := by
        rcases lt_trichotomy g.intercept 0 with hneg | hzero | hpos
        · have h' : ¬ (0 : ℝ) < g.intercept :=
            not_lt_of_gt (by exact_mod_cast hneg)
          simp [RootIntAtom.interior, rejects, hz, hneg, h', hneg.ne]
        · cases hg : g.strict <;> simp [RootIntAtom.interior, rejects, hz, hzero, hg]
        · have h' : (0 : ℝ) < g.intercept := by exact_mod_cast hpos
          simp [RootIntAtom.interior, rejects, hz, not_lt_of_gt hpos, h', hpos.ne']
      simp only [RootIntInterval.restrict, ite_eq_right hp, ite_eq_right hn, hGuard]
      by_cases hr : rejects = true
      · rw [ite_eq_left hr]
        exact ⟨fun h => (lt_asymm h.1 h.2).elim, fun h => (h.2 hr).elim⟩
      · rw [ite_eq_right hr]
        exact ⟨fun h => ⟨h, hr⟩, And.left⟩

#print axioms RootIntInterval.restrict_mem_iff

theorem guardedTerms_psi1_succ {y : ℝ} (hy : 0 < y) :
    psi1R (y + 1) = psi1R y - 1 / y ^ 2 := by
  let f (n : ℕ) := 1 / ((n : ℝ) + y) ^ 2
  have h := psi1R_hasSum hy
  have h' := psi1R_hasSum (show 0 < y + 1 by positivity)
  have hEq (n : ℕ) : 1 / ((n : ℝ) + (y + 1)) ^ 2 = f (n + 1) := by
    unfold f
    push_cast
    congr 2 <;> ring
  rw [← h.tsum_eq, ← h'.tsum_eq]
  simp only [hEq]
  have hsum : (∑ n ∈ Finset.range 1, f n) + ∑' n : ℕ, f (n + 1) = ∑' n : ℕ, f n :=
    h.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, f, Nat.cast_zero, zero_add] at hsum
  linarith only [hsum]

/-- The variable in which the bounds and guards are supplied. The payload is affine
in the physical variable in either case. -/
inductive GuardedCoordinate
  | direct
  | reciprocal

def GuardedCoordinate.primitive (coord : GuardedCoordinate) (a b z : ℚ) : ℚ :=
  match coord with
  | .direct => a * z + b * z ^ 2 / 2
  | .reciprocal => -a / z - b / (2 * z ^ 2)

def GuardedCoordinate.physicalWindow (coord : GuardedCoordinate) (l r : ℚ) : ℚ × ℚ :=
  match coord with
  | .direct => (l, r)
  | .reciprocal => (r⁻¹, l⁻¹)

/-- The finite endpoints and physical affine germ of one compiled guard conjunction. -/
structure GuardedAffineInterval where
  lower : ℚ
  upper : ℚ
  intercept : ℚ
  slope : ℚ

def GuardedAffineInterval.value (t : GuardedAffineInterval) (coord : GuardedCoordinate) : ℚ :=
  rootSumInterval t.lower t.upper (coord.primitive t.intercept t.slope)

noncomputable def GuardedAffineInterval.density (t : GuardedAffineInterval)
    (coord : GuardedCoordinate) (x : ℝ) : ℝ := by
  classical
  let bounds := coord.physicalWindow t.lower t.upper
  exact if t.lower < t.upper then
    (Ioo (bounds.1 : ℝ) (bounds.2 : ℝ)).indicator
      (fun w : ℝ => (t.intercept : ℝ) + (t.slope : ℝ) * w) x
  else 0

theorem GuardedAffineInterval.integrable_eval (t : GuardedAffineInterval)
    (coord : GuardedCoordinate) (h : coord = .reciprocal → 0 < t.lower) :
    Integrable (t.density coord) ∧
      (∫ x : ℝ, t.density coord x) = (t.value coord : ℝ) := by
  classical
  by_cases hl : t.lower < t.upper
  · let ab := coord.physicalWindow t.lower t.upper
    let a : ℝ := ab.1
    let b : ℝ := ab.2
    let F (x : ℝ) := (t.intercept : ℝ) + (t.slope : ℝ) * x
    have hab : a ≤ b := by
      cases coord with
      | direct =>
        change (t.lower : ℝ) ≤ (t.upper : ℝ)
        exact_mod_cast hl.le
      | reciprocal =>
        have hq := inv_anti₀ (h rfl) hl.le
        change ((t.upper⁻¹ : ℚ) : ℝ) ≤ (t.lower⁻¹ : ℚ)
        exact_mod_cast hq
    obtain ⟨hi, hv⟩ := affine_integral (t.intercept : ℝ) (t.slope : ℝ) a b
    have heq : t.density coord = (Ioo a b).indicator F := by
      funext x
      simp only [GuardedAffineInterval.density, if_pos hl]
      rfl
    rw [heq]
    refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hi).integrable_indicator
      measurableSet_Ioo, ?_⟩
    rw [integral_indicator measurableSet_Ioo]
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hv
    change (∫ x in Ioo a b, F x) = _
    rw [hv]
    simp only [GuardedAffineInterval.value, rootSumInterval, if_pos hl, Rat.cast_sub]
    cases coord with
    | direct =>
      simp only [a, b, ab, GuardedCoordinate.physicalWindow, GuardedCoordinate.primitive,
        Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      ring
    | reciprocal =>
      simp only [a, b, ab, GuardedCoordinate.physicalWindow, GuardedCoordinate.primitive,
        Rat.cast_inv, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_neg,
        Rat.cast_pow, Rat.cast_ofNat]
      simp only [div_eq_mul_inv, mul_inv, inv_pow]
      ring
  · have hzero : t.density coord = fun _ : ℝ => 0 := by
      funext x
      simp [GuardedAffineInterval.density, hl]
    rw [hzero]
    simp [GuardedAffineInterval.value, rootSumInterval, hl]

noncomputable def guardedAffineDensity (coord : GuardedCoordinate)
    (ts : List GuardedAffineInterval) (x : ℝ) : ℝ :=
  (ts.map fun t => t.density coord x).sum

def guardedAffineValue (coord : GuardedCoordinate) (ts : List GuardedAffineInterval) : ℚ :=
  (ts.map fun t => t.value coord).sum

theorem guardedAffine_integrable_eval (coord : GuardedCoordinate) (ts : List GuardedAffineInterval)
    (h : ∀ t ∈ ts, coord = .reciprocal → 0 < t.lower) :
    Integrable (guardedAffineDensity coord ts) ∧
      (∫ x : ℝ, guardedAffineDensity coord ts x) = (guardedAffineValue coord ts : ℝ) := by
  induction ts with
  | nil =>
    change Integrable (fun _ : ℝ => (0 : ℝ)) ∧ _ 
    simp [guardedAffineDensity, guardedAffineValue]
  | cons t ts ih =>
    have h₁ := t.integrable_eval coord (h t (by simp))
    have h₂ := ih (fun s hs => h s (by simp [hs]))
    simp only [guardedAffineDensity, guardedAffineValue, List.map_cons, List.sum_cons,
      Rat.cast_add] at ⊢
    refine ⟨h₁.1.add h₂.1, ?_⟩
    change (∫ x : ℝ, t.density coord x + guardedAffineDensity coord ts x) =
      (t.value coord : ℝ) + (guardedAffineValue coord ts : ℝ)
    rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]

#print axioms guardedAffine_integrable_eval

/-- Convert a rational affine test to an integer-coefficient test by positive scaling. -/
def RootAtom.toScaledInt (g : RootAtom) : RootIntAtom :=
  ⟨g.slope.num * (g.intercept.den : ℤ), g.intercept.num * (g.slope.den : ℤ), g.strict⟩

/-- Intersect the term's affine guards with the specified domain. -/
def guardedClip (lo hi : ℚ) (guards : List RootAtom) : RootIntInterval :=
  guards.foldl (fun i g => i.restrict g.toScaledInt)
    ⟨RootFraction.ofRat lo, RootFraction.ofRat hi⟩

theorem guardedClip_bounds (lo hi : ℚ) (guards : List RootAtom) :
    let i := guardedClip lo hi guards
    0 < i.lower.den ∧ 0 < i.upper.den ∧
      (i.live = true → lo ≤ i.lower.toRat ∧ i.upper.toRat ≤ hi) := by
  let step (i : RootIntInterval) (g : RootAtom) := i.restrict g.toScaledInt
  have hFold (gs : List RootAtom) (i : RootIntInterval)
      (hl : 0 < i.lower.den) (hr : 0 < i.upper.den) :
      let out := gs.foldl step i
      0 < out.lower.den ∧ 0 < out.upper.den ∧
        (out.live = true → i.lower.toRat ≤ out.lower.toRat ∧ out.upper.toRat ≤ i.upper.toRat) := by
    induction gs generalizing i with
    | nil => exact ⟨hl, hr, fun _ => ⟨le_rfl, le_rfl⟩⟩
    | cons g gs ih =>
      let next := step i g
      have hn := i.restrict_bounds g.toScaledInt hl hr
      have h := ih next hn.1 hn.2.1
      exact ⟨h.1, h.2.1, fun hv =>
        let ⟨hlo, hhi⟩ := h.2.2 hv
        let hp := h.2.2 hv
        let hLive : next.live = true :=
          (RootFraction.toRat_lt _ _ hn.1 hn.2.1).mpr
            (hp.1.trans_lt (((RootFraction.toRat_lt _ _ h.1 h.2.1).mp hv).trans_le hp.2))
        let hb := hn.2.2 hLive
        ⟨hb.2.1.trans hlo, hhi.trans hb.2.2⟩⟩
  let initial : RootIntInterval := ⟨RootFraction.ofRat lo, RootFraction.ofRat hi⟩
  have hl : 0 < initial.lower.den := by
    change (0 : ℤ) < (lo.den : ℤ)
    exact_mod_cast lo.den_pos
  have hr : 0 < initial.upper.den := by
    change (0 : ℤ) < (hi.den : ℤ)
    exact_mod_cast hi.den_pos
  have h := hFold guards initial hl hr
  have hlo : initial.lower.toRat = lo := Rat.num_divInt_den lo
  have hhi : initial.upper.toRat = hi := Rat.num_divInt_den hi
  dsimp only [guardedClip]
  refine ⟨h.1, h.2.1, fun hv => ?_⟩
  have hb := h.2.2 hv
  rw [hlo, hhi] at hb
  exact hb

/-- A rational affine payload restricted by an affine guard conjunction. -/
structure GuardedAffineTerm where
  guards : List RootAtom
  form : Form

def GuardedAffineTerm.emit (t : GuardedAffineTerm) (lo hi : ℚ) :
    Option GuardedAffineInterval :=
  let i := guardedClip lo hi t.guards
  if i.live then some ⟨i.lower.toRat, i.upper.toRat, t.form.u, t.form.v⟩ else none

def guardedAffineEmit (lo hi : ℚ) (ts : List GuardedAffineTerm) : List GuardedAffineInterval :=
  ts.filterMap (fun t => t.emit lo hi)

theorem guardedAffineEmit_bounds (lo hi : ℚ) (ts : List GuardedAffineTerm)
    {t : GuardedAffineInterval} (ht : t ∈ guardedAffineEmit lo hi ts) :
    lo ≤ t.lower ∧ t.lower < t.upper ∧ t.upper ≤ hi := by
  obtain ⟨a, _, he⟩ := List.mem_filterMap.mp ht
  unfold GuardedAffineTerm.emit at he
  let i := guardedClip lo hi a.guards
  have hb := guardedClip_bounds lo hi a.guards
  change (if i.live then some ⟨i.lower.toRat, i.upper.toRat, a.form.u, a.form.v⟩ else none) =
    some t at he
  split at he
  · rename_i hLive
    injection he with h
    subst t
    exact ⟨(hb.2.2 hLive).1, (RootFraction.toRat_lt _ _ hb.1 hb.2.1).mp hLive,
      (hb.2.2 hLive).2⟩
  · contradiction

theorem guardedAffine_guards_eval (coord : GuardedCoordinate) (lo hi : ℚ)
    (ts : List GuardedAffineTerm) (hLo : coord = .reciprocal → 0 < lo) :
    (∫ x : ℝ, guardedAffineDensity coord (guardedAffineEmit lo hi ts) x) =
      (guardedAffineValue coord (guardedAffineEmit lo hi ts) : ℝ) :=
  (guardedAffine_integrable_eval coord _ fun t ht hc =>
    (hLo hc).trans_le (guardedAffineEmit_bounds lo hi ts ht).1).2

end CatalanCore.Uniform.Content.Generic.UR
