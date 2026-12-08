module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealEnclosure
public import CatalanCore.Uniform.Decay.Class.CurveSignRealCandidate

@[expose] public section

/-!# ev-route: the rational interval layer for route checks

Rational intervals with `add`, `mul`, `pow` and the enclosure of a sparse polynomial
(`CandidatePolynomial`) over a box of rational intervals, each with its soundness lemma. This is the layer
the route check (`Route.lean`) evaluates; it is general: no root, kind or family name.
-/
namespace CatalanCore.Uniform.Decay.CurveSign

/-! ## Arithmetic -/


def RatInterval.add (I J : RatInterval) : RatInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩

theorem RatInterval.contains_add {I J : RatInterval} {x y : ℝ} (hx : I.Contains x)
    (hy : J.Contains y) : (I.add J).Contains (x + y) :=
  ⟨by simpa [RatInterval.add] using add_le_add hx.1 hy.1,
    by simpa [RatInterval.add] using add_le_add hx.2 hy.2⟩


def RatInterval.mul (I J : RatInterval) : RatInterval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

private theorem mul_between {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨hxa, hxb⟩ := hx
  obtain ⟨hyc, hyd⟩ := hy
  -- affine in `x` for fixed `y`, then affine in `y`
  have key : ∀ y : ℝ, c ≤ y → y ≤ d →
      min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    intro y _ _
    rcases le_total 0 y with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hxa h),
        (mul_le_mul_of_nonneg_right hxb h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxb h),
        (mul_le_mul_of_nonpos_right hxa h).trans (le_max_left _ _)⟩
  have key2 : ∀ u : ℝ, min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
    intro u
    rcases le_total 0 u with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hyc h),
        (mul_le_mul_of_nonneg_left hyd h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyd h),
        (mul_le_mul_of_nonpos_left hyc h).trans (le_max_left _ _)⟩
  obtain ⟨k1, k2⟩ := key y hyc hyd
  obtain ⟨ka1, ka2⟩ := key2 a
  obtain ⟨kb1, kb2⟩ := key2 b
  constructor
  · have hA : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ a * y := (min_le_left _ _).trans ka1
    have hB : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ b * y := (min_le_right _ _).trans kb1
    exact (le_min hA hB).trans k1
  · have hA : a * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := ka2.trans (le_max_left _ _)
    have hB : b * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := kb2.trans (le_max_right _ _)
    exact k2.trans (max_le hA hB)

theorem RatInterval.contains_mul {I J : RatInterval} {x y : ℝ} (hx : I.Contains x)
    (hy : J.Contains y) : (I.mul J).Contains (x * y) := by
  have h := mul_between hx hy
  simp only [RatInterval.mul, RatInterval.Contains, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact h

/-- Interval power by repeated multiplication (structural). -/

def RatInterval.pow (I : RatInterval) : ℕ → RatInterval
  | 0 => RatInterval.point 1
  | k + 1 => (RatInterval.pow I k).mul I

theorem RatInterval.contains_pow {I : RatInterval} {x : ℝ} (hx : I.Contains x) (k : ℕ) :
    (I.pow k).Contains (x ^ k) := by
  induction k with
  | zero => simpa [RatInterval.pow] using RatInterval.contains_point 1
  | succ k ih => rw [pow_succ]; exact RatInterval.contains_mul ih hx

end CatalanCore.Uniform.Decay.CurveSign

namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign

/-! ## Sparse polynomials over a box -/

/-- Product of the interval powers over the variables, in the order of the (kernel-reducible) list of
variables `vars`. -/

def ivMonomialProd {σ : Type} (vals : σ → RatInterval) (e : σ → ℕ) : List σ → RatInterval
  | [] => RatInterval.point 1
  | i :: rest => ((vals i).pow (e i)).mul (ivMonomialProd vals e rest)

theorem contains_ivMonomialProd {σ : Type} {vals : σ → RatInterval} {v : σ → ℝ}
    (hv : ∀ i, (vals i).Contains (v i)) (e : σ → ℕ) (vars : List σ) :
    (ivMonomialProd vals e vars).Contains ((vars.map fun i => v i ^ e i).prod) := by
  induction vars with
  | nil => simpa [ivMonomialProd] using RatInterval.contains_point 1
  | cons i rest ih =>
    simp only [ivMonomialProd, List.map_cons, List.prod_cons]
    exact RatInterval.contains_mul (RatInterval.contains_pow (hv i) _) ih

/-- Enclosure of one monomial, `vars` listing every variable of `σ` exactly once. -/

def ivMonomial {σ : Type} (vars : List σ) (vals : σ → RatInterval) (t : CandidateMonomial σ) :
    RatInterval :=
  (ivMonomialProd vals t.powers vars).scale t.coeff

/-- Enclosure of a sparse polynomial: the sum of the monomial enclosures (structural). -/

def ivPoly {σ : Type} (vars : List σ) (vals : σ → RatInterval) : CandidatePolynomial σ → RatInterval
  | [] => RatInterval.point 0
  | t :: rest => (ivMonomial vars vals t).add (ivPoly vars vals rest)

/-- The variable list is `Finset.univ`: every variable once. -/
def IsVarList {σ : Type} [Fintype σ] (vars : List σ) : Prop :=
  vars.Nodup ∧ ∀ i, i ∈ vars

theorem contains_ivPoly {σ : Type} [Fintype σ] [DecidableEq σ] {vars : List σ} (hvars : IsVarList vars)
    {vals : σ → RatInterval} {v : σ → ℝ} (hv : ∀ i, (vals i).Contains (v i))
    (p : CandidatePolynomial σ) :
    (ivPoly vars vals p).Contains (CandidatePolynomial.eval (Rat.castHom ℝ) v p) := by
  have hprod : ∀ e : σ → ℕ, (vars.map fun i => v i ^ e i).prod = ∏ i, v i ^ e i := by
    intro e
    have : vars.toFinset = Finset.univ := by
      ext i; simp [hvars.2 i]
    rw [← this, List.prod_toFinset _ hvars.1]
  induction p with
  | nil => simpa [ivPoly, CandidatePolynomial.eval] using RatInterval.contains_point 0
  | cons t rest ih =>
    have hm : (ivMonomial vars vals t).Contains (CandidatePolynomial.evalMonomial (Rat.castHom ℝ) v t) := by
      have h := RatInterval.contains_scale (contains_ivMonomialProd hv t.powers vars) t.coeff
      rw [hprod] at h
      simpa [ivMonomial, CandidatePolynomial.evalMonomial] using h
    have := RatInterval.contains_add hm ih
    simpa [ivPoly, CandidatePolynomial.eval] using this

end CatalanCore.Uniform.Decay.Machine
