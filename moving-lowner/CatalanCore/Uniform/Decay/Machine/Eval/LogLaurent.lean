module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTail
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedLog

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.flexible false

/-!# G1 (6 Dec, PHASE 1 = STATEMENTS ONLY): logarithmic Laurent germs and the finite part

ONE class `LogLaurent` of germs at the end `ρ = 0⁺` of a chart segment `(0, 1]`, ONE `Represents` link to a
function, closure lemmas, and ONE finite-part theorem `finitePart_of_represents`. Every integrand of every row
(`F'' dz`, `F' dz`, `F dz`, `z^k F' dz`, weighted forms, `F'/F dz`) is an instance (`EndJet`), starts are ends of
the reversed leg (`start_cov`), ends at infinity are radial chart ends of a ray (`ray_cov`).

Conventions.
* The variable is the real chart radius `ρ ∈ (0, 1]`; the chart variable is `τ = ρ τ*` (`τ*` absorbed in the
  coefficients). `ρ = 1` is the cut `t₁` (tube/chart hand-off), `ρ → 0⁺` the end. Ramification `e` of the uniformiser
  is the relation `ε = c ρ^e` between the cut-off `ε` and the radius (`CutoffIntegral`), nowhere else.
* A germ is `Σ_l (log ρ)^l Σ_i a_{l,i} ρ^{i-q}` (balls `a_{l,i}`, `i < len`) plus a remainder `≤ rem · ρ^ord`
  on the WHOLE segment `(0, 1]`.
* The soundness statements below are all proved (no `sorry` remains); the operations are real definitions.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset

/-! ## 1. The finite part with logarithmic powers -/

/-- `I(ε) = Σ_l (log ε)^l Q_l(ε^{-1/e}) + L + o(1)` as `ε → 0⁺`, `Q_0` without constant term. For `Q = [P, C r]`
this is `HasFinitePartE` (`hasFinitePartE_iff_logE`). Higher powers of `log ε` occur from germs with logarithms
(e.g. `∫ F dz` when `F` has a logarithm at the end). -/
def HasFinitePartLogE (e : ℕ) (I : ℝ → ℂ) (Q : List (Polynomial ℂ)) (L : ℂ) : Prop :=
  (Q.headD 0).coeff 0 = 0 ∧
    Tendsto (fun ε : ℝ => I ε - ∑ l ∈ range Q.length,
      Complex.log (ε : ℂ) ^ l * (Q.getD l 0).eval (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 L)

/-- The old notion is the case of log degree at most one with constant log coefficient. -/
theorem hasFinitePartE_iff_logE {e : ℕ} {I : ℝ → ℂ} {P : Polynomial ℂ} {r L : ℂ} :
    HasFinitePartE e I P r L ↔ HasFinitePartLogE e I [P, Polynomial.C r] L := by
  unfold HasFinitePartE HasFinitePartLogE
  constructor <;> rintro ⟨h0, h⟩ <;> refine ⟨by simpa using h0, h.congr fun ε => ?_⟩ <;>
    simp [Finset.sum_range_succ] <;> ring

/-! ## 2. The class `𝓛` -/

structure LogLaurent where
  /-- poles: the lowest power is `ρ^{-q}` -/
  q : ℕ
  /-- `coeffs[l].get i` encloses `a_{l,i}`, the coefficient of `(log ρ)^l ρ^{i-q}` -/
  coeffs : List BSeries
  /-- remainder exponent -/
  ord : ℤ
  /-- remainder constant (nonnegative) -/
  rem : ℚ

namespace LogLaurent

def ser (A : LogLaurent) (l : ℕ) : BSeries := A.coeffs.getD l ⟨[]⟩
def logDeg (A : LogLaurent) : ℕ := A.coeffs.length - 1
def maxLen (A : LogLaurent) : ℕ := (A.coeffs.map BSeries.len).foldl max 0
def minLen (A : LogLaurent) : ℕ := (A.coeffs.map BSeries.len).foldl min A.maxLen
/-- the effective pole order (poles of the explicit part and of the remainder bound) -/
def pole (A : LogLaurent) : ℕ := max A.q (-A.ord).toNat

/-- a coefficient array `a l i` is enclosed. -/
def Enc (S : ℕ) (A : LogLaurent) (a : ℕ → ℕ → ℂ) : Prop := ∀ l, (A.ser l).Contains S (a l)

/-- the explicit part -/
noncomputable def evalAt (A : LogLaurent) (a : ℕ → ℕ → ℂ) (ρ : ℝ) : ℂ :=
  ∑ l ∈ range A.coeffs.length, (Real.log ρ : ℂ) ^ l *
    ∑ i ∈ range (A.ser l).len, a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))

/-- `f` is the germ `A` with the coefficient array `a`, on the whole segment `(0, 1]`. -/
def RepresentsBy (S : ℕ) (A : LogLaurent) (a : ℕ → ℕ → ℂ) (f : ℝ → ℂ) : Prop :=
  A.Enc S a ∧ 0 ≤ A.rem ∧ ContinuousOn f (Set.Ioc 0 1) ∧
    ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖f ρ - A.evalAt a ρ‖ ≤ (A.rem : ℝ) * ρ ^ A.ord

def Represents (S : ℕ) (A : LogLaurent) (f : ℝ → ℂ) : Prop := ∃ a, A.RepresentsBy S a f

/-! ### Operations (balls) -/

/-- sum of absolute values of all coefficient balls -/
def coefNorm (S : ℕ) (A : LogLaurent) : ℚ :=
  ∑ l ∈ range A.coeffs.length, ∑ i ∈ range (A.ser l).len, FBall.normUp S ((A.ser l).get i)

/-- bound of `‖f‖ ρ^{pole} / (1 - log ρ)^{logDeg}` on `(0, 1]` -/
def norm (S : ℕ) (A : LogLaurent) : ℚ := A.coefNorm S + A.rem

/-- constants: `c` (remainder zero, any `ord` admissible) -/
def const (c : FBall) (ord : ℤ) : LogLaurent := ⟨0, [⟨[c]⟩], ord, 0⟩

/-- a polynomial in `ρ` with ball coefficients (remainder zero) -/
def poly (B : BSeries) (ord : ℤ) : LogLaurent := ⟨0, [B], ord, 0⟩

def addPad (A B : BSeries) : BSeries :=
  ⟨(List.range (max A.len B.len)).map fun i => FBall.add (A.get i) (B.get i)⟩

def shiftTo (A : LogLaurent) (q : ℕ) : List BSeries := A.coeffs.map (BSeries.shift (q - A.q))

def add (A B : LogLaurent) : LogLaurent :=
  let q := max A.q B.q
  let la := A.shiftTo q
  let lb := B.shiftTo q
  ⟨q, (List.range (max la.length lb.length)).map fun l => addPad (la.getD l ⟨[]⟩) (lb.getD l ⟨[]⟩),
    min A.ord B.ord, A.rem + B.rem⟩

def neg (A : LogLaurent) : LogLaurent := { A with coeffs := A.coeffs.map BSeries.neg }

def sub (A B : LogLaurent) : LogLaurent := A.add B.neg

def smul (S : ℕ) (c : FBall) (A : LogLaurent) : LogLaurent :=
  { A with coeffs := A.coeffs.map (BSeries.scale S c), rem := A.rem * FBall.normUp S c }

/-- Cauchy product with truncation to the shorter series; the remainder absorbs the cross terms, the dropped
products and the logarithm weights (`ρ (1 - log ρ)^Λ ≤ Λ^Λ`). -/
def mul (S : ℕ) (A B : LogLaurent) : LogLaurent :=
  let n := A.coeffs.length + B.coeffs.length - 1
  let lam := A.logDeg + B.logDeg
  let E : ℤ := min (A.ord - B.pole) (min (B.ord - A.q) ((min A.minLen B.minLen : ℕ) - A.q - B.q))
  ⟨A.q + B.q,
    (List.range n).map fun m =>
      ((List.range (m + 1)).filter fun l => l < A.coeffs.length ∧ m - l < B.coeffs.length).foldl
        (fun acc l => addPad acc (BSeries.mul S (A.ser l) (B.ser (m - l)))) ⟨[]⟩,
    E - 1,
    ((lam : ℚ) ^ lam) * (A.rem * B.norm S + A.coefNorm S * B.rem + A.coefNorm S * B.coefNorm S)⟩

def one (S : ℕ) (ord : ℤ) : LogLaurent := const (FBall.one S) ord

def pow (S : ℕ) (A : LogLaurent) : ℕ → LogLaurent
  | 0 => one S A.ord
  | k + 1 => (pow S A k).mul S A

/-! ### Primitive (zero constant) and the end constant -/

def divIntPow (s : ℤ) (k : ℕ) (b : FBall) : FBall :=
  FBall.scaleDiv (s.natAbs ^ k) (if s < 0 ∧ k % 2 = 1 then FBall.neg b else b)

/-- `∫ ρ^{s-1} (log ρ)^l = ρ^s Σ_{m ≤ l} (-1)^{l-m} (l!/m!) (log ρ)^m / s^{l-m+1}` for `s ≠ 0`,
`∫ ρ^{-1} (log ρ)^l = (log ρ)^{l+1}/(l+1)`; coefficient of `(log ρ)^m ρ^{i-q}`. -/
def primBall (A : LogLaurent) (m i : ℕ) : FBall :=
  if i = 0 then FBall.zero else
  let s : ℤ := (i : ℤ) - (A.q : ℤ)
  if s = 0 then (if 1 ≤ m then FBall.scaleDiv m ((A.ser (m - 1)).get (i - 1)) else FBall.zero)
  else ((List.range A.coeffs.length).filter (fun l => m ≤ l)).foldl
    (fun acc l => FBall.add acc (divIntPow s (l - m + 1)
      (FBall.mulInt ((-1) ^ (l - m) * ((l.descFactorial (l - m) : ℕ) : ℤ)) ((A.ser l).get (i - 1)))))
    FBall.zero

/-- the formal primitive with zero constant; the remainder integrates to `rem ρ^{ord+1}/(ord+1)` (`0 ≤ ord`). -/
def primitiveFormal (A : LogLaurent) : LogLaurent :=
  let N := max (A.maxLen + 1) (A.q + 1)
  ⟨A.q, (List.range (A.coeffs.length + 1)).map (fun m => ⟨(List.range N).map (A.primBall m)⟩),
    A.ord + 1, A.rem / ((A.ord + 1 : ℤ) : ℚ)⟩

/-- add the integration constant `c` (the end value of the primitive) at `ρ^0 (log ρ)^0`. -/
def addConst (A : LogLaurent) (c : FBall) : LogLaurent :=
  { A with coeffs := A.coeffs.mapIdx fun l B =>
      if l = 0 then ⟨(List.range (max B.len (A.q + 1))).map fun i =>
        if i = A.q then FBall.add (B.get i) c else B.get i⟩ else B }

def primitive (A : LogLaurent) (c : FBall) : LogLaurent := A.primitiveFormal.addConst c

/-- the same formal primitive on exact coefficients (the specification of `primBall`) -/
noncomputable def primCoeff (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m i : ℕ) : ℂ :=
  if i = 0 then 0 else
  let s : ℤ := (i : ℤ) - (A.q : ℤ)
  if s = 0 then (if 1 ≤ m then (if i - 1 < (A.ser (m - 1)).len then a (m - 1) (i - 1) else 0) / (m : ℂ) else 0)
  else ∑ l ∈ (range A.coeffs.length).filter (fun l => m ≤ l),
    ((-1 : ℂ) ^ (l - m) * ((l.descFactorial (l - m) : ℕ) : ℂ) / (s : ℂ) ^ (l - m + 1)) *
      (if i - 1 < (A.ser l).len then a l (i - 1) else 0)

/-- `G` is a primitive of `g` (germ `A`) with end constant enclosed by `c0`:
`G(ρ) - (formal primitive)(ρ) → c ∈ c0` as `ρ → 0⁺`. -/
def PrimitiveOf (S : ℕ) (A : LogLaurent) (g G : ℝ → ℂ) (c0 : FBall) : Prop :=
  ContinuousOn G (Set.Ioc 0 1) ∧ (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (g ρ) ρ) ∧
    ∃ a, A.RepresentsBy S a g ∧ ∃ c : ℂ, c0.Contains S c ∧
      Tendsto (fun ρ : ℝ => G ρ - A.primitiveFormal.evalAt (A.primCoeff a) ρ) (𝓝[>] 0) (𝓝 c)

/-! ### Reciprocal of a unit germ -/

/-- `1/f` for `f = ρ^ν (b_0 + b_1 ρ + …)`, `ν = i0 - q`, no logarithms, all coefficients below `i0` exactly zero,
`b_0` certified nonzero; `m > 0` is the lower bound `m ρ^ν ≤ ‖f‖` on `(0, 1]`. Remainder:
`1/f - T⁻¹ = -(1/f)(E + R T⁻¹)` with `E` the dropped terms of `B̃ · inv(B̃)`. -/
def inv? (S : ℕ) (A : LogLaurent) (m : ℚ) (i0 : ℕ) : Option LogLaurent :=
  if A.coeffs.length = 1 ∧ 0 < m ∧
      (List.range i0).all (fun i => decide (((A.ser 0).get i).re = 0 ∧ ((A.ser 0).get i).im = 0 ∧
        ((A.ser 0).get i).rad = 0)) then
    let Bt : BSeries := ⟨(A.ser 0).coeffs.drop i0⟩
    (BSeries.inv? S Bt).map fun Ib =>
      let ν : ℤ := (i0 : ℤ) - (A.q : ℤ)
      ⟨ν.toNat, [BSeries.shift (-ν).toNat Ib], min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν),
        (⟨0, [Ib], 0, 0⟩ : LogLaurent).coefNorm S / m *
          ((⟨0, [Bt], 0, 0⟩ : LogLaurent).coefNorm S + A.rem)⟩
  else none

/-! ### Formal derivative of the explicit part -/

def derivBall (A : LogLaurent) (m i : ℕ) : FBall :=
  FBall.add (FBall.mulInt ((i : ℤ) - (A.q : ℤ)) ((A.ser m).get i))
    (FBall.mulInt ((m : ℤ) + 1) ((A.ser (m + 1)).get i))

/-- the formal derivative `d/dρ` of the explicit part (the remainder is NOT tracked: `rem = 0`). -/
def derivExplicit (A : LogLaurent) : LogLaurent :=
  ⟨A.q + 1, (List.range A.coeffs.length).map (fun m => ⟨(List.range A.maxLen).map (A.derivBall m)⟩), 0, 0⟩

noncomputable def derivCoeff (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m i : ℕ) : ℂ :=
  (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) * (if i < (A.ser m).len then a m i else 0) +
    ((m : ℂ) + 1) * (if i < (A.ser (m + 1)).len then a (m + 1) i else 0)

/-! ### The finite-part ball -/

/-- the value at the cut `ρ = 1`: only `log⁰` survives -/
def valueAtOne (A : LogLaurent) : FBall :=
  BSeries.bsum (((List.range (A.ser 0).len)).map fun i => (A.ser 0).get i)

/-- the constant monomial of `A` in the cut-off variable: `ρ^0 (log ρ)^l = ((log ε - log c)/e)^l` contributes
`(-log c / e)^l`; every other monomial has a nonconstant power of `ε` or a vanishing one. `lc ∋ log c`. -/
def constEps (S e : ℕ) (lc : FBall) (A : LogLaurent) : FBall :=
  BSeries.bsum ((List.range A.coeffs.length).map fun l =>
    FBall.mul S ((A.ser l).get A.q) (FBall.pow S (FBall.scaleDiv e (FBall.neg lc)) l))

/-- ball for `FP ∫_{ρ_ε}^1 g = G(1) - const(G) + ∫_0^1 R`, `G` the formal primitive of the explicit part;
`∫_0^1 R` is bounded by `rem/(ord+1)` (`0 ≤ ord`). -/
def finitePartBall (S e : ℕ) (lc : FBall) (A : LogLaurent) : FBall :=
  let P := A.primitiveFormal
  FBall.add (FBall.sub P.valueAtOne (P.constEps S e lc))
    ⟨0, 0, ⌈(S : ℚ) * (A.rem / ((A.ord + 1 : ℤ) : ℚ))⌉₊⟩

/-! ### Algebra of the explicit part (proof infrastructure) -/

theorem foldl_max_ge (xs : List ℕ) (i : ℕ) : i ≤ xs.foldl max i := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih => exact le_trans (le_max_left i a) (ih _)

theorem le_foldl_max {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) (i : ℕ) : x ≤ xs.foldl max i := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_trans (le_max_right i x) (foldl_max_ge xs _)
    · exact ih h _

theorem foldl_min_le_init (xs : List ℕ) (i : ℕ) : xs.foldl min i ≤ i := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih => exact le_trans (ih _) (min_le_left i a)

theorem foldl_min_le {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) (i : ℕ) : xs.foldl min i ≤ x := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_trans (foldl_min_le_init xs _) (min_le_right i x)
    · exact ih h _

theorem ser_of_lt {A : LogLaurent} {l : ℕ} (h : l < A.coeffs.length) : A.ser l = A.coeffs[l] := by
  simp [ser, List.getD_eq_getElem?_getD, h]

theorem ser_of_ge {A : LogLaurent} {l : ℕ} (h : A.coeffs.length ≤ l) : A.ser l = ⟨[]⟩ := by
  simp [ser, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem len_ser_of_ge {A : LogLaurent} {l : ℕ} (h : A.coeffs.length ≤ l) : (A.ser l).len = 0 := by
  rw [ser_of_ge h]; rfl

theorem len_le_maxLen (A : LogLaurent) (l : ℕ) : (A.ser l).len ≤ A.maxLen := by
  by_cases hl : l < A.coeffs.length
  · rw [ser_of_lt hl]
    exact le_foldl_max (List.mem_map.mpr ⟨_, List.getElem_mem hl, rfl⟩) 0
  · rw [len_ser_of_ge (not_lt.mp hl)]; exact Nat.zero_le _

theorem minLen_le_len (A : LogLaurent) {l : ℕ} (hl : l < A.coeffs.length) : A.minLen ≤ (A.ser l).len := by
  rw [ser_of_lt hl]
  exact foldl_min_le (List.mem_map.mpr ⟨_, List.getElem_mem hl, rfl⟩) _

/-- coefficient array extended by zero outside the series lengths -/
noncomputable def ea (A : LogLaurent) (a : ℕ → ℕ → ℂ) (l i : ℕ) : ℂ :=
  if i < (A.ser l).len then a l i else 0

/-- evaluation of a coefficient array on explicit ranges -/
noncomputable def evalRaw (q L N : ℕ) (c : ℕ → ℕ → ℂ) (ρ : ℝ) : ℂ :=
  ∑ l ∈ range L, (Real.log ρ : ℂ) ^ l * ∑ i ∈ range N, c l i * (ρ : ℂ) ^ ((i : ℤ) - (q : ℤ))

/-- every ball (including the padding zeros) encloses the array entry -/
def EncAll (S : ℕ) (A : LogLaurent) (c : ℕ → ℕ → ℂ) : Prop :=
  ∀ l j, ((A.ser l).get j).Contains S (c l j)

theorem _root_.CatalanCore.Uniform.Decay.Machine.Eval.BSeries.get_of_ge {B : BSeries} {j : ℕ}
    (h : B.len ≤ j) : B.get j = FBall.zero := by
  simp [BSeries.get, BSeries.len, List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at *

theorem _root_.CatalanCore.Uniform.Decay.Machine.Eval.FBall.zero_contains {S : ℕ} {z : ℂ}
    (h : FBall.zero.Contains S z) : z = 0 := by
  have h' : ‖z - FBall.zero.cen S‖ ≤ 0 := by
    have h2 := h
    unfold FBall.Contains at h2
    simpa [FBall.zero] using h2
  have : z - FBall.zero.cen S = 0 := norm_le_zero_iff.mp h'
  simpa [FBall.cen, FBall.zero, Complex.ext_iff] using this

theorem _root_.CatalanCore.Uniform.Decay.Machine.Eval.BSeries.contains_all {S : ℕ} {B : BSeries}
    {b : ℕ → ℂ} (h : B.Contains S b) (j : ℕ) :
    (B.get j).Contains S (if j < B.len then b j else 0) := by
  by_cases hj : j < B.len
  · rw [if_pos hj]; exact h j hj
  · rw [if_neg hj, BSeries.get_of_ge (not_lt.mp hj)]; exact FBall.zero_sound S

theorem encAll_ea {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.Enc S a) : A.EncAll S (A.ea a) :=
  fun l j => BSeries.contains_all (h l) j

theorem EncAll.enc {S : ℕ} {A : LogLaurent} {c : ℕ → ℕ → ℂ} (h : A.EncAll S c) : A.Enc S c :=
  fun l j _ => h l j

theorem EncAll.vanish {S : ℕ} {A : LogLaurent} {c : ℕ → ℕ → ℂ} (h : A.EncAll S c) {l i : ℕ}
    (hi : (A.ser l).len ≤ i) : c l i = 0 := by
  have := h l i
  rw [BSeries.get_of_ge hi] at this
  exact FBall.zero_contains this

theorem EncAll.ea_eq {S : ℕ} {A : LogLaurent} {c : ℕ → ℕ → ℂ} (h : A.EncAll S c) : A.ea c = c := by
  funext l i
  unfold ea
  by_cases hi : i < (A.ser l).len
  · rw [if_pos hi]
  · rw [if_neg hi]; exact (h.vanish (not_lt.mp hi)).symm

theorem evalAt_eq_raw (A : LogLaurent) (a : ℕ → ℕ → ℂ) {L N : ℕ} (hL : A.coeffs.length ≤ L)
    (hN : ∀ l, (A.ser l).len ≤ N) (ρ : ℝ) : A.evalAt a ρ = evalRaw A.q L N (A.ea a) ρ := by
  unfold evalAt evalRaw
  have h1 : ∀ l, ∑ i ∈ range (A.ser l).len, a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) =
      ∑ i ∈ range N, A.ea a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
    intro l
    calc _ = ∑ i ∈ range (A.ser l).len, A.ea a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [ea, Finset.mem_range.mp hi]
      _ = _ := by
          refine Finset.sum_subset (Finset.range_subset_range.mpr (hN l)) fun i _ hi => ?_
          simp [ea, Finset.mem_range] at hi ⊢
          intro h; omega
  rw [Finset.sum_congr rfl fun l _ => by rw [h1 l]]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hL) fun l _ hl => ?_
  have hl' : A.coeffs.length ≤ l := by simpa using hl
  have : ∀ i, A.ea a l i = 0 := fun i => by simp [ea, len_ser_of_ge hl']
  simp [this]

theorem evalAt_eq_raw_of_encAll {S : ℕ} {A : LogLaurent} {c : ℕ → ℕ → ℂ} (h : A.EncAll S c) {L N : ℕ}
    (hL : A.coeffs.length ≤ L) (hN : ∀ l, (A.ser l).len ≤ N) (ρ : ℝ) :
    A.evalAt c ρ = evalRaw A.q L N c ρ := by
  rw [evalAt_eq_raw A c hL hN, h.ea_eq]

theorem evalRaw_shift (q d L n : ℕ) (c : ℕ → ℕ → ℂ) (ρ : ℝ) :
    evalRaw (q + d) L (d + n) (fun l i => if d ≤ i then c l (i - d) else 0) ρ = evalRaw q L n c ρ := by
  unfold evalRaw
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [Finset.sum_range_add]
  have h0 : ∑ x ∈ range d, (if d ≤ x then c l (x - d) else 0) * (ρ : ℂ) ^ ((x : ℤ) - ((q + d : ℕ) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have : ¬ d ≤ x := by simpa using Finset.mem_range.mp hx
    simp [this]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((d + j : ℕ) : ℤ) - ((q + d : ℕ) : ℤ) = (j : ℤ) - (q : ℤ) := by push_cast; ring
  rw [e]
  simp

theorem evalRaw_congr_range {q L N N' : ℕ} {c : ℕ → ℕ → ℂ} (hNN : N ≤ N')
    (hz : ∀ l, l < L → ∀ i, N ≤ i → c l i = 0) (ρ : ℝ) : evalRaw q L N c ρ = evalRaw q L N' c ρ := by
  unfold evalRaw
  refine Finset.sum_congr rfl fun l hl => ?_
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.mpr hNN) fun i hi hi' => ?_
  have := hz l (Finset.mem_range.mp hl) i (by simpa using hi')
  simp [this]

theorem evalRaw_add (q L N : ℕ) (c d : ℕ → ℕ → ℂ) (ρ : ℝ) :
    evalRaw q L N (fun l i => c l i + d l i) ρ = evalRaw q L N c ρ + evalRaw q L N d ρ := by
  unfold evalRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem evalRaw_smul (q L N : ℕ) (v : ℂ) (c : ℕ → ℕ → ℂ) (ρ : ℝ) :
    evalRaw q L N (fun l i => v * c l i) ρ = v * evalRaw q L N c ρ := by
  unfold evalRaw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : ∑ i ∈ range N, v * c l i * (ρ : ℂ) ^ ((i : ℤ) - (q : ℤ)) =
      v * ∑ i ∈ range N, c l i * (ρ : ℂ) ^ ((i : ℤ) - (q : ℤ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

end LogLaurent

namespace BSeries

theorem get_shift (m : ℕ) (B : BSeries) (j : ℕ) :
    (shift m B).get j = if m ≤ j then B.get (j - m) else FBall.zero := by
  by_cases h : m ≤ j
  · rw [if_pos h]
    simp only [shift, get, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simpa using h)]
    simp
  · rw [if_neg h]
    simp only [shift, get, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using not_le.mp h)]
    simp [List.getElem?_replicate, not_le.mp h]

end BSeries

namespace LogLaurent

theorem get_addPad (X Y : BSeries) (j : ℕ) : (addPad X Y).get j = FBall.add (X.get j) (Y.get j) := by
  by_cases h : j < max X.len Y.len
  · simp only [addPad, BSeries.get, List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_range h]
    simp [BSeries.get]
  · have h1 : X.len ≤ j := by omega
    have h2 : Y.len ≤ j := by omega
    rw [BSeries.get_of_ge h1, BSeries.get_of_ge h2]
    have : (addPad X Y).len ≤ j := by simpa [addPad, BSeries.len] using h
    rw [BSeries.get_of_ge this]
    simp [FBall.add, FBall.zero]

theorem len_ser_empty : (⟨[]⟩ : BSeries).len = 0 := rfl

theorem getD_map_ser (A : LogLaurent) (f : BSeries → BSeries) (hf : f ⟨[]⟩ = ⟨[]⟩) (l : ℕ) :
    (A.coeffs.map f).getD l ⟨[]⟩ = f (A.ser l) := by
  by_cases h : l < A.coeffs.length
  · rw [ser_of_lt h]; simp [List.getD_eq_getElem?_getD, h]
  · rw [ser_of_ge (not_lt.mp h), hf]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using not_lt.mp h)]

/-- shifted series, empty beyond the number of log powers -/
def shOr (d : ℕ) (A : LogLaurent) (l : ℕ) : BSeries :=
  if l < A.coeffs.length then BSeries.shift d (A.ser l) else ⟨[]⟩

theorem getD_shiftTo (A : LogLaurent) (q l : ℕ) : (A.shiftTo q).getD l ⟨[]⟩ = shOr (q - A.q) A l := by
  unfold shiftTo shOr
  by_cases h : l < A.coeffs.length
  · rw [if_pos h, ser_of_lt h]; simp [List.getD_eq_getElem?_getD, h]
  · rw [if_neg h]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h)]

theorem shOr_get {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.EncAll S a) (d l j : ℕ) :
    ((shOr d A l).get j).Contains S (if d ≤ j then a l (j - d) else 0) := by
  unfold shOr
  by_cases hl : l < A.coeffs.length
  · rw [if_pos hl, BSeries.get_shift]
    by_cases hd : d ≤ j
    · simp only [hd, if_true]; exact h l (j - d)
    · simp only [hd, if_false]; exact FBall.zero_sound S
  · rw [if_neg hl, BSeries.get_of_ge (by simp [BSeries.len])]
    have : a l (j - d) = 0 := h.vanish (by rw [len_ser_of_ge (not_lt.mp hl)]; exact Nat.zero_le _)
    by_cases hd : d ≤ j
    · simp only [hd, if_true, this]; exact FBall.zero_sound S
    · simp only [hd, if_false]; exact FBall.zero_sound S

theorem length_add (A B : LogLaurent) :
    (A.add B).coeffs.length = max A.coeffs.length B.coeffs.length := by
  simp [add, shiftTo]

theorem ser_add (A B : LogLaurent) (l : ℕ) :
    (A.add B).ser l = if l < max A.coeffs.length B.coeffs.length then
      addPad (shOr (max A.q B.q - A.q) A l) (shOr (max A.q B.q - B.q) B l) else ⟨[]⟩ := by
  by_cases hl : l < max A.coeffs.length B.coeffs.length
  · rw [if_pos hl]
    have : l < (A.add B).coeffs.length := by rw [length_add]; exact hl
    rw [ser_of_lt this]
    have e1 : (A.add B).coeffs[l] = addPad ((A.shiftTo (max A.q B.q)).getD l ⟨[]⟩)
        ((B.shiftTo (max A.q B.q)).getD l ⟨[]⟩) := by
      simp [add, List.getElem_map, List.getElem_range]
    rw [e1, getD_shiftTo, getD_shiftTo]
  · rw [if_neg hl]
    exact ser_of_ge (by rw [length_add]; omega)

theorem add_encAll {S : ℕ} {A B : LogLaurent} {a b : ℕ → ℕ → ℂ} (ha : A.EncAll S a) (hb : B.EncAll S b) :
    (A.add B).EncAll S (fun l i =>
      (if (max A.q B.q - A.q) ≤ i then a l (i - (max A.q B.q - A.q)) else 0) +
      (if (max A.q B.q - B.q) ≤ i then b l (i - (max A.q B.q - B.q)) else 0)) := by
  intro l j
  rw [ser_add]
  by_cases hl : l < max A.coeffs.length B.coeffs.length
  · rw [if_pos hl, get_addPad]
    exact FBall.add_sound (shOr_get ha _ l j) (shOr_get hb _ l j)
  · rw [if_neg hl, BSeries.get_of_ge (by simp [BSeries.len])]
    have h1 : a l (j - (max A.q B.q - A.q)) = 0 :=
      ha.vanish (by rw [len_ser_of_ge (by omega)]; exact Nat.zero_le _)
    have h2 : b l (j - (max A.q B.q - B.q)) = 0 :=
      hb.vanish (by rw [len_ser_of_ge (by omega)]; exact Nat.zero_le _)
    by_cases d1 : max A.q B.q - A.q ≤ j <;> by_cases d2 : max A.q B.q - B.q ≤ j <;>
      simp [d1, d2, h1, h2] <;> exact FBall.zero_sound S

theorem evalAt_ea (A : LogLaurent) (a : ℕ → ℕ → ℂ) (ρ : ℝ) : A.evalAt (A.ea a) ρ = A.evalAt a ρ := by
  unfold evalAt
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [ea, Finset.mem_range.mp hi]

theorem evalAt_add {S : ℕ} {A B : LogLaurent} {a b : ℕ → ℕ → ℂ} (ha : A.EncAll S a) (hb : B.EncAll S b)
    (ρ : ℝ) : (A.add B).evalAt (fun l i =>
      (if (max A.q B.q - A.q) ≤ i then a l (i - (max A.q B.q - A.q)) else 0) +
      (if (max A.q B.q - B.q) ≤ i then b l (i - (max A.q B.q - B.q)) else 0)) ρ =
    A.evalAt a ρ + B.evalAt b ρ := by
  have hcE := add_encAll ha hb
  generalize hdA : max A.q B.q - A.q = dA at hcE ⊢
  generalize hdB : max A.q B.q - B.q = dB at hcE ⊢
  have hLC : (A.add B).coeffs.length ≤ max A.coeffs.length B.coeffs.length := by rw [length_add]
  have hN : ∀ l, (A.add B).maxLen + A.maxLen + B.maxLen + dA + dB ≥ ((A.add B).ser l).len := fun l => by
    have := len_le_maxLen (A.add B) l; omega
  rw [evalAt_eq_raw_of_encAll hcE hLC hN ρ]
  have hq : (A.add B).q = max A.q B.q := rfl
  rw [hq]
  refine (evalRaw_add _ _ _ (fun l i => if dA ≤ i then a l (i - dA) else 0)
    (fun l i => if dB ≤ i then b l (i - dB) else 0) ρ).trans ?_
  congr 1
  · have e1 : max A.q B.q = A.q + dA := by omega
    have hn : ∀ l, (A.ser l).len ≤ (A.add B).maxLen + A.maxLen + B.maxLen + dA + dB - dA := fun l => by
      have := len_le_maxLen A l; omega
    rw [evalAt_eq_raw_of_encAll ha (le_max_left _ _) hn ρ, ← evalRaw_shift A.q dA _ _ a ρ, e1]
    congr 1; omega
  · have e1 : max A.q B.q = B.q + dB := by omega
    have hn : ∀ l, (B.ser l).len ≤ (A.add B).maxLen + A.maxLen + B.maxLen + dA + dB - dB := fun l => by
      have := len_le_maxLen B l; omega
    rw [evalAt_eq_raw_of_encAll hb (le_max_right _ _) hn ρ, ← evalRaw_shift B.q dB _ _ b ρ, e1]
    congr 1; omega

theorem evalAt_neg (A : LogLaurent) (a : ℕ → ℕ → ℂ) (ρ : ℝ) :
    A.neg.evalAt (fun l i => -a l i) ρ = -A.evalAt a ρ := by
  have hs : ∀ l, A.neg.ser l = BSeries.neg (A.ser l) := fun l => getD_map_ser A BSeries.neg rfl l
  unfold evalAt
  have hlen : A.neg.coeffs.length = A.coeffs.length := by simp [LogLaurent.neg]
  have hq : A.neg.q = A.q := rfl
  rw [hlen, hq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (A.neg.ser l).len = (A.ser l).len := by rw [hs l]; simp [BSeries.neg, BSeries.len]
  rw [this, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem evalAt_smul (S : ℕ) (c : FBall) (v : ℂ) (A : LogLaurent) (a : ℕ → ℕ → ℂ) (ρ : ℝ) :
    (A.smul S c).evalAt (fun l i => v * a l i) ρ = v * A.evalAt a ρ := by
  have hs : ∀ l, (A.smul S c).ser l = BSeries.scale S c (A.ser l) := fun l =>
    getD_map_ser A (BSeries.scale S c) (by simp [BSeries.scale]) l
  unfold evalAt
  have hlen : (A.smul S c).coeffs.length = A.coeffs.length := by simp [LogLaurent.smul]
  have hq : (A.smul S c).q = A.q := rfl
  rw [hlen, hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : ((A.smul S c).ser l).len = (A.ser l).len := by rw [hs l]; simp [BSeries.scale, BSeries.len]
  rw [this]
  have h2 : ∑ i ∈ range (A.ser l).len, v * a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) =
      v * ∑ i ∈ range (A.ser l).len, a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]; ring

theorem zpow_mono_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {m n : ℤ} (h : m ≤ n) : ρ ^ n ≤ ρ ^ m :=
  zpow_le_zpow_right_of_le_one₀ h0 h1 h

/-! ### Cauchy products with truncation -/

theorem tri_sum (F : ℕ → ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range n, ∑ i ∈ range (k + 1), F i (k - i) = ∑ i ∈ range n, ∑ j ∈ range (n - i), F i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i), F i j =
        ∑ i ∈ range (n + 1), (∑ j ∈ range (n - i), F i j + F i (n - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : n + 1 - i = n - i + 1 := by have := Finset.mem_range.mp hi; omega
      rw [this, Finset.sum_range_succ]
    rw [h1, Finset.sum_add_distrib, Finset.sum_range_succ (fun i => ∑ j ∈ range (n - i), F i j) n]
    simp [add_comm]

theorem tri_ite (F : ℕ → ℕ → ℂ) {n lx ly : ℕ} (hx : n ≤ lx) (hy : n ≤ ly) :
    ∑ i ∈ range n, ∑ j ∈ range (n - i), F i j =
      ∑ i ∈ range lx, ∑ j ∈ range ly, if i + j < n then F i j else 0 := by
  have h1 : ∀ i, ∑ j ∈ range ly, (if i + j < n then F i j else 0) = ∑ j ∈ range (n - i), F i j := by
    intro i
    symm
    calc ∑ j ∈ range (n - i), F i j = ∑ j ∈ range (n - i), (if i + j < n then F i j else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          rw [if_pos (by omega)]
      _ = _ := by
          refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
          have := Finset.mem_range.not.mp hj
          rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hx) fun i _ hi => ?_
  have : n ≤ i := by simpa using hi
  simp [Nat.sub_eq_zero_of_le this]

theorem regroup (H : ℕ → ℕ → ℂ) (LA LB : ℕ) :
    ∑ m ∈ range (LA + LB - 1), ∑ l ∈ range (m + 1), (if l < LA ∧ m - l < LB then H l (m - l) else 0) =
      ∑ la ∈ range LA, ∑ lb ∈ range LB, H la lb := by
  rcases Nat.eq_zero_or_pos LA with rfl | hA
  · simp
  rcases Nat.eq_zero_or_pos LB with rfl | hB
  · simp
  rw [tri_sum (fun l j => if l < LA ∧ j < LB then H l j else 0) (LA + LB - 1)]
  have h2 : ∀ la, la < LA → ∑ j ∈ range (LA + LB - 1 - la), (if la < LA ∧ j < LB then H la j else 0) =
      ∑ j ∈ range LB, H la j := by
    intro la hla
    symm
    calc ∑ j ∈ range LB, H la j = ∑ j ∈ range LB, (if la < LA ∧ j < LB then H la j else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_pos ⟨hla, Finset.mem_range.mp hj⟩]
      _ = _ := by
          refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
          have := Finset.mem_range.not.mp hj
          rw [if_neg (by omega)]
  have h3 : ∑ la ∈ range (LA + LB - 1), ∑ j ∈ range (LA + LB - 1 - la),
      (if la < LA ∧ j < LB then H la j else 0) = ∑ la ∈ range LA, ∑ j ∈ range (LA + LB - 1 - la),
      (if la < LA ∧ j < LB then H la j else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun la _ hla => ?_
    have := Finset.mem_range.not.mp hla
    exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
  rw [h3]
  exact Finset.sum_congr rfl fun la hla => h2 la (Finset.mem_range.mp hla)

theorem norm_czpow {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) : ‖(ρ : ℂ) ^ k‖ = ρ ^ k := by
  rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ.le]

theorem pair_trunc (x y : ℕ → ℂ) (lx ly qa qb : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ i ∈ range lx, x i * (ρ : ℂ) ^ ((i : ℤ) - qa)) * (∑ j ∈ range ly, y j * (ρ : ℂ) ^ ((j : ℤ) - qb)) -
      ∑ k ∈ range (min lx ly), (∑ i ∈ range (k + 1), x i * y (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((qa + qb : ℕ) : ℤ)) =
    ∑ i ∈ range lx, ∑ j ∈ range ly, if min lx ly ≤ i + j then
      x i * y j * (ρ : ℂ) ^ (((i + j : ℕ) : ℤ) - ((qa + qb : ℕ) : ℤ)) else 0 := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set F : ℕ → ℕ → ℂ := fun i j => x i * y j * (ρ : ℂ) ^ (((i + j : ℕ) : ℤ) - ((qa + qb : ℕ) : ℤ)) with hF
  have e1 : (∑ i ∈ range lx, x i * (ρ : ℂ) ^ ((i : ℤ) - qa)) * (∑ j ∈ range ly, y j * (ρ : ℂ) ^ ((j : ℤ) - qb)) =
      ∑ i ∈ range lx, ∑ j ∈ range ly, F i j := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hF]
    have : (((i + j : ℕ) : ℤ) - ((qa + qb : ℕ) : ℤ)) = ((i : ℤ) - qa) + ((j : ℤ) - qb) := by push_cast; ring
    rw [this, zpow_add₀ hρ']; ring
  have e2 : ∑ k ∈ range (min lx ly), (∑ i ∈ range (k + 1), x i * y (k - i)) *
      (ρ : ℂ) ^ ((k : ℤ) - ((qa + qb : ℕ) : ℤ)) = ∑ k ∈ range (min lx ly), ∑ i ∈ range (k + 1), F i (k - i) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i + (k - i) = k := by have := Finset.mem_range.mp hi; omega
    simp only [hF, this]
  rw [e1, e2, tri_sum F, tri_ite F (min_le_left lx ly) (min_le_right lx ly), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i + j < min lx ly
  · rw [if_pos h, if_neg (by omega)]; ring
  · rw [if_neg h, if_pos (by omega)]; ring

theorem pair_trunc_norm (x y : ℕ → ℂ) (lx ly qa qb M : ℕ) (hM : M ≤ min lx ly) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ‖(∑ i ∈ range lx, x i * (ρ : ℂ) ^ ((i : ℤ) - qa)) * (∑ j ∈ range ly, y j * (ρ : ℂ) ^ ((j : ℤ) - qb)) -
      ∑ k ∈ range (min lx ly), (∑ i ∈ range (k + 1), x i * y (k - i)) *
        (ρ : ℂ) ^ ((k : ℤ) - ((qa + qb : ℕ) : ℤ))‖ ≤
    ρ ^ ((M : ℤ) - ((qa + qb : ℕ) : ℤ)) * ((∑ i ∈ range lx, ‖x i‖) * (∑ j ∈ range ly, ‖y j‖)) := by
  rw [pair_trunc x y lx ly qa qb hρ]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : min lx ly ≤ i + j
  · rw [if_pos h, norm_mul, norm_mul, norm_czpow hρ]
    have : ρ ^ (((i + j : ℕ) : ℤ) - ((qa + qb : ℕ) : ℤ)) ≤ ρ ^ ((M : ℤ) - ((qa + qb : ℕ) : ℤ)) :=
      zpow_mono_le hρ hρ1 (by omega)
    calc ‖x i‖ * ‖y j‖ * ρ ^ (((i + j : ℕ) : ℤ) - ((qa + qb : ℕ) : ℤ))
        ≤ ‖x i‖ * ‖y j‖ * ρ ^ ((M : ℤ) - ((qa + qb : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · rw [if_neg h, norm_zero]
    positivity

theorem foldl_addPad_get {S : ℕ} (X : ℕ → BSeries) (x : ℕ → ℕ → ℂ)
    (hX : ∀ l j, ((X l).get j).Contains S (x l j)) (ls : List ℕ) :
    ∀ (acc : BSeries) (v : ℕ → ℂ), (∀ j, (acc.get j).Contains S (v j)) →
      ∀ j, ((ls.foldl (fun acc l => addPad acc (X l)) acc).get j).Contains S
        (v j + (ls.map (fun l => x l j)).sum) := by
  induction ls with
  | nil => intro acc v hv j; simpa using hv j
  | cons l ls ih =>
    intro acc v hv j
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := ih (addPad acc (X l)) (fun j => v j + x l j)
      (fun j => by rw [get_addPad]; exact FBall.add_sound (hv j) (hX l j)) j
    rwa [add_assoc] at this

theorem sum_filter_map (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℂ) (ls : List ℕ) :
    ((ls.filter (fun l => decide (p l))).map f).sum = (ls.map fun l => if p l then f l else 0).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

/-- the series of the product at log power `m` -/
def mulSer (S : ℕ) (A B : LogLaurent) (m : ℕ) : BSeries :=
  ((List.range (m + 1)).filter fun l => l < A.coeffs.length ∧ m - l < B.coeffs.length).foldl
    (fun acc l => addPad acc (BSeries.mul S (A.ser l) (B.ser (m - l)))) ⟨[]⟩

theorem length_mul (S : ℕ) (A B : LogLaurent) :
    (A.mul S B).coeffs.length = A.coeffs.length + B.coeffs.length - 1 := by
  simp [LogLaurent.mul]

theorem ser_mul (S : ℕ) (A B : LogLaurent) (m : ℕ) :
    (A.mul S B).ser m = if m < A.coeffs.length + B.coeffs.length - 1 then mulSer S A B m else ⟨[]⟩ := by
  by_cases hm : m < A.coeffs.length + B.coeffs.length - 1
  · rw [if_pos hm]
    have : m < (A.mul S B).coeffs.length := by rw [length_mul]; exact hm
    rw [ser_of_lt this]
    simp [LogLaurent.mul, mulSer, List.getElem_map, List.getElem_range]
  · rw [if_neg hm]
    exact ser_of_ge (by rw [length_mul]; omega)

/-- coefficient array of the truncated product -/
noncomputable def mulArr (A B : LogLaurent) (a b : ℕ → ℕ → ℂ) (m i : ℕ) : ℂ :=
  ∑ l ∈ range (m + 1), if l < A.coeffs.length ∧ m - l < B.coeffs.length then
    (if i < min (A.ser l).len (B.ser (m - l)).len then BSeries.seqMul (a l) (b (m - l)) i else 0) else 0

theorem mul_encAll {S : ℕ} (hS : 0 < S) {A B : LogLaurent} {a b : ℕ → ℕ → ℂ} (ha : A.EncAll S a)
    (hb : B.EncAll S b) : (A.mul S B).EncAll S (mulArr A B a b) := by
  intro m j
  rw [ser_mul]
  by_cases hm : m < A.coeffs.length + B.coeffs.length - 1
  · rw [if_pos hm]
    unfold mulSer
    have hX : ∀ l j, ((BSeries.mul S (A.ser l) (B.ser (m - l))).get j).Contains S
        (if j < min (A.ser l).len (B.ser (m - l)).len then BSeries.seqMul (a l) (b (m - l)) j else 0) := by
      intro l j
      have := BSeries.contains_all (BSeries.mul_sound hS (fun j _ => ha l j : (A.ser l).Contains S (a l))
        (fun j _ => hb (m - l) j : (B.ser (m - l)).Contains S (b (m - l)))) j
      rwa [BSeries.len_mul] at this
    have := foldl_addPad_get (S := S) (fun l => BSeries.mul S (A.ser l) (B.ser (m - l)))
      (fun l j => if j < min (A.ser l).len (B.ser (m - l)).len then BSeries.seqMul (a l) (b (m - l)) j else 0)
      hX ((List.range (m + 1)).filter fun l => l < A.coeffs.length ∧ m - l < B.coeffs.length) ⟨[]⟩
      (fun _ => 0) (fun j => by rw [BSeries.get_of_ge (by simp [BSeries.len])]; exact FBall.zero_sound S) j
    convert this using 1
    simp only [zero_add]
    unfold mulArr
    rw [sum_filter_map (fun l => l < A.coeffs.length ∧ m - l < B.coeffs.length), BSeries.list_sum_range]
  · rw [if_neg hm, BSeries.get_of_ge (by simp [BSeries.len])]
    have : mulArr A B a b m j = 0 := by
      unfold mulArr
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [if_neg]
      have := Finset.mem_range.mp hl
      omega
    rw [this]
    exact FBall.zero_sound S

/-- the (la, lb) block of the product -/
noncomputable def pairH (A B : LogLaurent) (a b : ℕ → ℕ → ℂ) (ρ : ℝ) (la lb : ℕ) : ℂ :=
  (Real.log ρ : ℂ) ^ la * (Real.log ρ : ℂ) ^ lb *
    ∑ k ∈ range (min (A.ser la).len (B.ser lb).len),
      (∑ i ∈ range (k + 1), a la i * b lb (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((A.q + B.q : ℕ) : ℤ))

theorem evalAt_mul {S : ℕ} (hS : 0 < S) {A B : LogLaurent} {a b : ℕ → ℕ → ℂ} (ha : A.EncAll S a)
    (hb : B.EncAll S b) (ρ : ℝ) :
    (A.mul S B).evalAt (mulArr A B a b) ρ =
      ∑ la ∈ range A.coeffs.length, ∑ lb ∈ range B.coeffs.length, pairH A B a b ρ la lb := by
  have hc := mul_encAll hS ha hb
  have hN : ∀ l, ((A.mul S B).ser l).len ≤ A.maxLen + B.maxLen + (A.mul S B).maxLen := fun l => by
    have := len_le_maxLen (A.mul S B) l; omega
  rw [evalAt_eq_raw_of_encAll hc (le_of_eq (length_mul S A B)) hN ρ, ← regroup (pairH A B a b ρ)]
  have hq : (A.mul S B).q = A.q + B.q := rfl
  rw [hq]
  unfold evalRaw
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold mulArr
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlm : l ≤ m := by have := Finset.mem_range.mp hl; omega
  by_cases hcond : l < A.coeffs.length ∧ m - l < B.coeffs.length
  · simp only [if_pos hcond]
    have hnl : min (A.ser l).len (B.ser (m - l)).len ≤ A.maxLen + B.maxLen + (A.mul S B).maxLen := by
      have := len_le_maxLen A l; have := len_le_maxLen B (m - l); omega
    have hsub : (range (A.maxLen + B.maxLen + (A.mul S B).maxLen)).filter
        (fun i => i < min (A.ser l).len (B.ser (m - l)).len) =
        range (min (A.ser l).len (B.ser (m - l)).len) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have : ∑ i ∈ range (A.maxLen + B.maxLen + (A.mul S B).maxLen),
        (if i < min (A.ser l).len (B.ser (m - l)).len then BSeries.seqMul (a l) (b (m - l)) i else 0) *
          (ρ : ℂ) ^ ((i : ℤ) - ((A.q + B.q : ℕ) : ℤ)) =
        ∑ k ∈ range (min (A.ser l).len (B.ser (m - l)).len),
          (∑ i ∈ range (k + 1), a l i * b (m - l) (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((A.q + B.q : ℕ) : ℤ)) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, hsub]
      rfl
    rw [this]
    unfold pairH
    have hp : (Real.log ρ : ℂ) ^ m = (Real.log ρ : ℂ) ^ l * (Real.log ρ : ℂ) ^ (m - l) := by
      rw [← pow_add, Nat.add_sub_cancel' hlm]
    rw [hp]
  · simp only [if_neg hcond, zero_mul, Finset.sum_const_zero, mul_zero]

theorem rho_u_pow_le (Λ : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    ρ * (1 - Real.log ρ) ^ Λ ≤ (Λ : ℝ) ^ Λ := by
  rcases Nat.eq_zero_or_pos Λ with rfl | hΛ
  · simpa using h1
  have hΛ' : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hs : 0 ≤ -Real.log ρ := by have := Real.log_nonpos h0.le h1; linarith
  set s := -Real.log ρ with hsdef
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have h1' : 1 - Real.log ρ ≤ Λ * Real.exp (s / Λ) := by
    have := Real.add_one_le_exp (s / Λ)
    have e : (Λ : ℝ) * (s / Λ + 1) = s + Λ := by field_simp
    nlinarith
  have hpos : 0 ≤ 1 - Real.log ρ := by linarith
  have h2 : (1 - Real.log ρ) ^ Λ ≤ ((Λ : ℝ) * Real.exp (s / Λ)) ^ Λ := pow_le_pow_left₀ hpos h1' Λ
  have h3 : ((Λ : ℝ) * Real.exp (s / Λ)) ^ Λ = (Λ : ℝ) ^ Λ * Real.exp s := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp
  have hρ : ρ = Real.exp (-s) := by rw [hsdef, neg_neg, Real.exp_log h0]
  calc ρ * (1 - Real.log ρ) ^ Λ ≤ ρ * ((Λ : ℝ) ^ Λ * Real.exp s) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) h0.le
    _ = (Λ : ℝ) ^ Λ := by
        rw [hρ, mul_comm ((Λ : ℝ) ^ Λ), ← mul_assoc, ← Real.exp_add]; simp

theorem sumNorm_le {S : ℕ} (hS : 0 < S) {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.EncAll S a) :
    ∑ l ∈ range A.coeffs.length, ∑ i ∈ range (A.ser l).len, ‖a l i‖ ≤ (A.coefNorm S : ℝ) := by
  unfold coefNorm
  rw [Rat.cast_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Rat.cast_sum]
  exact Finset.sum_le_sum fun i _ => FBall.norm_le_normUp hS (h l i)

theorem coefNorm_nonneg (S : ℕ) (A : LogLaurent) : (0 : ℝ) ≤ (A.coefNorm S : ℝ) := by
  have : (0 : ℚ) ≤ A.coefNorm S := by
    unfold coefNorm; exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => by
      unfold FBall.normUp; positivity
  exact_mod_cast this

theorem one_le_u {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : 1 ≤ 1 - Real.log ρ := by
  have := Real.log_nonpos hρ.le hρ1; linarith

theorem norm_evalAt_le {S : ℕ} (hS : 0 < S) {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.EncAll S a) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ‖A.evalAt a ρ‖ ≤ (A.coefNorm S : ℝ) * ρ ^ (-(A.q : ℤ)) * (1 - Real.log ρ) ^ A.logDeg := by
  have hu := one_le_u hρ hρ1
  have hlog : |Real.log ρ| ≤ 1 - Real.log ρ := by
    rw [abs_of_nonpos (Real.log_nonpos hρ.le hρ1)]; linarith
  unfold evalAt
  refine (norm_sum_le _ _).trans ?_
  unfold coefNorm
  rw [Rat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : l ≤ A.logDeg := by unfold logDeg; have := Finset.mem_range.mp hl; omega
  have hSum : ‖∑ i ∈ range (A.ser l).len, a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))‖ ≤
      (((∑ i ∈ range (A.ser l).len, FBall.normUp S ((A.ser l).get i) : ℚ)) : ℝ) * ρ ^ (-(A.q : ℤ)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_czpow hρ]
    exact mul_le_mul (FBall.norm_le_normUp hS (h l i)) (zpow_mono_le hρ hρ1 (by omega)) (by positivity)
      ((norm_nonneg _).trans (FBall.norm_le_normUp hS (h l i)))
  calc ‖(Real.log ρ : ℂ) ^ l * ∑ i ∈ range (A.ser l).len, a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))‖
      = |Real.log ρ| ^ l * ‖∑ i ∈ range (A.ser l).len, a l i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (1 - Real.log ρ) ^ A.logDeg * ((((∑ i ∈ range (A.ser l).len, FBall.normUp S ((A.ser l).get i) : ℚ)) : ℝ) *
          ρ ^ (-(A.q : ℤ))) :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hlog l).trans (pow_le_pow_right₀ hu hl')) hSum
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_le_rep {S : ℕ} (hS : 0 < S) {A : LogLaurent} {f : ℝ → ℂ} (hf : A.Represents S f) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ‖f ρ‖ ≤ (A.norm S : ℝ) * ρ ^ (-(A.pole : ℤ)) * (1 - Real.log ρ) ^ A.logDeg := by
  obtain ⟨a, ha, hA0, hAc, hAb⟩ := hf
  have hE := norm_evalAt_le hS (encAll_ea ha) hρ hρ1
  rw [evalAt_ea] at hE
  have hu := one_le_u hρ hρ1
  have hd1 : 1 ≤ (1 - Real.log ρ) ^ A.logDeg := one_le_pow₀ hu
  have hq : ρ ^ (-(A.q : ℤ)) ≤ ρ ^ (-(A.pole : ℤ)) :=
    zpow_mono_le hρ hρ1 (by have : A.q ≤ A.pole := le_max_left _ _; omega)
  have ho : ρ ^ A.ord ≤ ρ ^ (-(A.pole : ℤ)) :=
    zpow_mono_le hρ hρ1 (by
      have h1 : (-A.ord).toNat ≤ A.pole := le_max_right _ _
      have h2 := Int.self_le_toNat (-A.ord)
      omega)
  have hcn : (0 : ℝ) ≤ (A.coefNorm S : ℝ) := by
    have : (0 : ℚ) ≤ A.coefNorm S := by
      unfold coefNorm; exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => by
        unfold FBall.normUp; positivity
    exact_mod_cast this
  have hr : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hA0
  have hnorm : ((A.norm S : ℚ) : ℝ) = (A.coefNorm S : ℝ) + (A.rem : ℝ) := by unfold norm; push_cast; ring
  rw [hnorm]
  have h1 := hAb ρ ⟨hρ, hρ1⟩
  have hf' : ‖f ρ‖ ≤ ‖A.evalAt a ρ‖ + ‖f ρ - A.evalAt a ρ‖ := by
    calc ‖f ρ‖ = ‖A.evalAt a ρ + (f ρ - A.evalAt a ρ)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have hp : (0 : ℝ) ≤ ρ ^ (-(A.pole : ℤ)) := zpow_nonneg hρ.le _
  have e1 : (A.coefNorm S : ℝ) * ρ ^ (-(A.q : ℤ)) * (1 - Real.log ρ) ^ A.logDeg ≤
      (A.coefNorm S : ℝ) * ρ ^ (-(A.pole : ℤ)) * (1 - Real.log ρ) ^ A.logDeg := by gcongr
  have e2 : (A.rem : ℝ) * ρ ^ A.ord ≤ (A.rem : ℝ) * ρ ^ (-(A.pole : ℤ)) * (1 - Real.log ρ) ^ A.logDeg := by
    calc (A.rem : ℝ) * ρ ^ A.ord ≤ (A.rem : ℝ) * ρ ^ (-(A.pole : ℤ)) := by gcongr
      _ = (A.rem : ℝ) * ρ ^ (-(A.pole : ℤ)) * 1 := by ring
      _ ≤ _ := by gcongr
  nlinarith [hE, h1, hf', e1, e2]

theorem trunc_err_le {S : ℕ} (hS : 0 < S) {A B : LogLaurent} {a b : ℕ → ℕ → ℂ} (ha : A.EncAll S a)
    (hb : B.EncAll S b) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ‖A.evalAt a ρ * B.evalAt b ρ - (A.mul S B).evalAt (mulArr A B a b) ρ‖ ≤
      (1 - Real.log ρ) ^ (A.logDeg + B.logDeg) *
        ρ ^ (((min A.minLen B.minLen : ℕ) : ℤ) - ((A.q + B.q : ℕ) : ℤ)) *
        ((A.coefNorm S : ℝ) * (B.coefNorm S : ℝ)) := by
  rw [evalAt_mul hS ha hb]
  have hu := one_le_u hρ hρ1
  have hlog : |Real.log ρ| ≤ 1 - Real.log ρ := by
    rw [abs_of_nonpos (Real.log_nonpos hρ.le hρ1)]; linarith
  have e : A.evalAt a ρ * B.evalAt b ρ - ∑ la ∈ range A.coeffs.length, ∑ lb ∈ range B.coeffs.length, pairH A B a b ρ la lb =
      ∑ la ∈ range A.coeffs.length, ∑ lb ∈ range B.coeffs.length,
        (Real.log ρ : ℂ) ^ la * (Real.log ρ : ℂ) ^ lb *
          ((∑ i ∈ range (A.ser la).len, a la i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))) *
            (∑ j ∈ range (B.ser lb).len, b lb j * (ρ : ℂ) ^ ((j : ℤ) - (B.q : ℤ))) -
          ∑ k ∈ range (min (A.ser la).len (B.ser lb).len),
            (∑ i ∈ range (k + 1), a la i * b lb (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((A.q + B.q : ℕ) : ℤ))) := by
    unfold evalAt
    rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun la _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lb _ => ?_
    unfold pairH
    ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ la ∈ range A.coeffs.length, ∀ lb ∈ range B.coeffs.length,
      ‖(Real.log ρ : ℂ) ^ la * (Real.log ρ : ℂ) ^ lb *
          ((∑ i ∈ range (A.ser la).len, a la i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))) *
            (∑ j ∈ range (B.ser lb).len, b lb j * (ρ : ℂ) ^ ((j : ℤ) - (B.q : ℤ))) -
          ∑ k ∈ range (min (A.ser la).len (B.ser lb).len),
            (∑ i ∈ range (k + 1), a la i * b lb (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((A.q + B.q : ℕ) : ℤ)))‖ ≤
        (1 - Real.log ρ) ^ (A.logDeg + B.logDeg) *
          (ρ ^ (((min A.minLen B.minLen : ℕ) : ℤ) - ((A.q + B.q : ℕ) : ℤ)) *
            ((∑ i ∈ range (A.ser la).len, ‖a la i‖) * (∑ j ∈ range (B.ser lb).len, ‖b lb j‖))) := by
    intro la hla lb hlb
    have hla' := Finset.mem_range.mp hla
    have hlb' := Finset.mem_range.mp hlb
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hM : min A.minLen B.minLen ≤ min (A.ser la).len (B.ser lb).len :=
      min_le_min (minLen_le_len A hla') (minLen_le_len B hlb')
    have hpt := pair_trunc_norm (a la) (b lb) (A.ser la).len (B.ser lb).len A.q B.q _ hM hρ hρ1
    have hpow : |Real.log ρ| ^ la * |Real.log ρ| ^ lb ≤ (1 - Real.log ρ) ^ (A.logDeg + B.logDeg) := by
      rw [← pow_add]
      refine (pow_le_pow_left₀ (abs_nonneg _) hlog _).trans (pow_le_pow_right₀ hu ?_)
      unfold logDeg; omega
    calc |Real.log ρ| ^ la * |Real.log ρ| ^ lb * ‖(∑ i ∈ range (A.ser la).len, a la i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))) *
            (∑ j ∈ range (B.ser lb).len, b lb j * (ρ : ℂ) ^ ((j : ℤ) - (B.q : ℤ))) -
          ∑ k ∈ range (min (A.ser la).len (B.ser lb).len),
            (∑ i ∈ range (k + 1), a la i * b lb (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((A.q + B.q : ℕ) : ℤ))‖
        ≤ (1 - Real.log ρ) ^ (A.logDeg + B.logDeg) * ‖(∑ i ∈ range (A.ser la).len, a la i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))) *
            (∑ j ∈ range (B.ser lb).len, b lb j * (ρ : ℂ) ^ ((j : ℤ) - (B.q : ℤ))) -
          ∑ k ∈ range (min (A.ser la).len (B.ser lb).len),
            (∑ i ∈ range (k + 1), a la i * b lb (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((A.q + B.q : ℕ) : ℤ))‖ := by
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpt (by positivity)
  refine (Finset.sum_le_sum fun la hla => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun lb hlb => key la hla lb hlb)).trans ?_
  have hsum : ∑ la ∈ range A.coeffs.length, ∑ lb ∈ range B.coeffs.length,
      (1 - Real.log ρ) ^ (A.logDeg + B.logDeg) *
        (ρ ^ (((min A.minLen B.minLen : ℕ) : ℤ) - ((A.q + B.q : ℕ) : ℤ)) *
          ((∑ i ∈ range (A.ser la).len, ‖a la i‖) * (∑ j ∈ range (B.ser lb).len, ‖b lb j‖))) =
      (1 - Real.log ρ) ^ (A.logDeg + B.logDeg) *
        ρ ^ (((min A.minLen B.minLen : ℕ) : ℤ) - ((A.q + B.q : ℕ) : ℤ)) *
        ((∑ la ∈ range A.coeffs.length, ∑ i ∈ range (A.ser la).len, ‖a la i‖) *
          (∑ lb ∈ range B.coeffs.length, ∑ j ∈ range (B.ser lb).len, ‖b lb j‖)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun la _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lb _ => ?_
    ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (sumNorm_le hS ha) (sumNorm_le hS hb)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (coefNorm_nonneg S A))
    (by have := zpow_nonneg hρ.le (((min A.minLen B.minLen : ℕ) : ℤ) - ((A.q + B.q : ℕ) : ℤ)); positivity)

theorem coefNormQ_nonneg (S : ℕ) (A : LogLaurent) : (0 : ℚ) ≤ A.coefNorm S := by
  unfold coefNorm; exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => by
    unfold FBall.normUp; positivity

theorem term_le {K ρ u : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hu : 1 ≤ u) {e E : ℤ} {d lam : ℕ}
    (he : E ≤ e) (hd : d ≤ lam) (hu' : ρ * u ^ lam ≤ (lam : ℝ) ^ lam) :
    K * ρ ^ e * u ^ d ≤ (lam : ℝ) ^ lam * K * ρ ^ (E - 1) := by
  have h1 : ρ ^ e ≤ ρ ^ E := zpow_mono_le hρ hρ1 he
  have h2 : u ^ d ≤ u ^ lam := pow_le_pow_right₀ hu hd
  have h3 : ρ ^ E = ρ ^ (E - 1) * ρ := by rw [zpow_sub_one₀ hρ.ne']; field_simp
  have hp : 0 ≤ ρ ^ E := zpow_nonneg hρ.le _
  have hq : 0 ≤ ρ ^ (E - 1) := zpow_nonneg hρ.le _
  calc K * ρ ^ e * u ^ d ≤ K * ρ ^ E * u ^ lam := by
        have : 0 ≤ u ^ d := by positivity
        gcongr
    _ = K * ρ ^ (E - 1) * (ρ * u ^ lam) := by rw [h3]; ring
    _ ≤ K * ρ ^ (E - 1) * (lam : ℝ) ^ lam := mul_le_mul_of_nonneg_left hu' (mul_nonneg hK hq)
    _ = _ := by ring

theorem represents_mul' {S : ℕ} (hS : 0 < S) {A B : LogLaurent} {f g : ℝ → ℂ}
    (hf : A.Represents S f) (hg : B.Represents S g) : (A.mul S B).Represents S (fun ρ => f ρ * g ρ) := by
  have hfR := hf
  have hgR := hg
  obtain ⟨a, ha, hA0, hAc, hAb⟩ := hf
  obtain ⟨b, hb, hB0, hBc, hBb⟩ := hg
  have ha' := encAll_ea ha
  have hb' := encAll_ea hb
  have hrA : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hA0
  have hrB : (0 : ℝ) ≤ (B.rem : ℝ) := by exact_mod_cast hB0
  have hcA := coefNorm_nonneg S A
  have hcB := coefNorm_nonneg S B
  refine ⟨mulArr A B (A.ea a) (B.ea b), (mul_encAll hS ha' hb').enc, ?_, hAc.mul hBc, ?_⟩
  · show (0 : ℚ) ≤ (((A.logDeg + B.logDeg : ℕ) : ℚ) ^ (A.logDeg + B.logDeg)) *
      (A.rem * B.norm S + A.coefNorm S * B.rem + A.coefNorm S * B.coefNorm S)
    have h1 := coefNormQ_nonneg S A
    have h2 := coefNormQ_nonneg S B
    have : (0 : ℚ) ≤ B.norm S := by unfold norm; exact add_nonneg h2 hB0
    positivity
  · intro ρ hρ
    obtain ⟨hρ0, hρ1⟩ := hρ
    set u := 1 - Real.log ρ with hu_def
    have hu : 1 ≤ u := one_le_u hρ0 hρ1
    set lam := A.logDeg + B.logDeg with hlam
    have hu' : ρ * u ^ lam ≤ (lam : ℝ) ^ lam := rho_u_pow_le lam hρ0 hρ1
    have hT3 := trunc_err_le hS ha' hb' hρ0 hρ1
    rw [evalAt_ea, evalAt_ea] at hT3
    have hnA := norm_evalAt_le hS ha' hρ0 hρ1
    rw [evalAt_ea] at hnA
    have hnB := norm_le_rep hS hgR hρ0 hρ1
    have h1 := hAb ρ ⟨hρ0, hρ1⟩
    have h2 := hBb ρ ⟨hρ0, hρ1⟩
    have hdec : f ρ * g ρ - (A.mul S B).evalAt (mulArr A B (A.ea a) (B.ea b)) ρ =
        (f ρ - A.evalAt a ρ) * g ρ + A.evalAt a ρ * (g ρ - B.evalAt b ρ) +
          (A.evalAt a ρ * B.evalAt b ρ - (A.mul S B).evalAt (mulArr A B (A.ea a) (B.ea b)) ρ) := by ring
    rw [show (fun ρ => f ρ * g ρ) ρ = f ρ * g ρ from rfl, hdec]
    set Ee : ℤ := min (A.ord - (B.pole : ℤ)) (min (B.ord - (A.q : ℤ))
      (((min A.minLen B.minLen : ℕ) : ℤ) - (A.q : ℤ) - (B.q : ℤ))) with hEe
    have hord : (A.mul S B).ord = Ee - 1 := rfl
    have hrem : (((A.mul S B).rem : ℚ) : ℝ) = (lam : ℝ) ^ lam *
        ((A.rem : ℝ) * ((B.coefNorm S : ℝ) + (B.rem : ℝ)) + (A.coefNorm S : ℝ) * (B.rem : ℝ) +
          (A.coefNorm S : ℝ) * (B.coefNorm S : ℝ)) := by
      show ((((lam : ℚ) ^ lam * (A.rem * B.norm S + A.coefNorm S * B.rem + A.coefNorm S * B.coefNorm S) : ℚ)) : ℝ) = _
      unfold norm; push_cast; ring
    rw [hord, hrem]
    have hnormB : ((B.norm S : ℚ) : ℝ) = (B.coefNorm S : ℝ) + (B.rem : ℝ) := by unfold norm; push_cast; ring
    rw [hnormB] at hnB
    -- the three terms
    have T1 : ‖(f ρ - A.evalAt a ρ) * g ρ‖ ≤ (lam : ℝ) ^ lam * ((A.rem : ℝ) * ((B.coefNorm S : ℝ) + (B.rem : ℝ))) *
        ρ ^ (Ee - 1) := by
      rw [norm_mul]
      have hg' : ‖g ρ‖ ≤ ((B.coefNorm S : ℝ) + (B.rem : ℝ)) * ρ ^ (-(B.pole : ℤ)) * u ^ B.logDeg := hnB
      calc ‖f ρ - A.evalAt a ρ‖ * ‖g ρ‖ ≤ ((A.rem : ℝ) * ρ ^ A.ord) *
            (((B.coefNorm S : ℝ) + (B.rem : ℝ)) * ρ ^ (-(B.pole : ℤ)) * u ^ B.logDeg) :=
            mul_le_mul h1 hg' (norm_nonneg _) (mul_nonneg hrA (zpow_nonneg hρ0.le _))
        _ = ((A.rem : ℝ) * ((B.coefNorm S : ℝ) + (B.rem : ℝ))) * ρ ^ (A.ord - (B.pole : ℤ)) * u ^ B.logDeg := by
            rw [sub_eq_add_neg, zpow_add₀ hρ0.ne']; ring
        _ ≤ _ := term_le (mul_nonneg hrA (add_nonneg hcB hrB)) hρ0 hρ1 hu (min_le_left _ _)
              (by unfold logDeg at *; omega) hu'
    have T2 : ‖A.evalAt a ρ * (g ρ - B.evalAt b ρ)‖ ≤ (lam : ℝ) ^ lam * ((A.coefNorm S : ℝ) * (B.rem : ℝ)) *
        ρ ^ (Ee - 1) := by
      rw [norm_mul]
      calc ‖A.evalAt a ρ‖ * ‖g ρ - B.evalAt b ρ‖ ≤ ((A.coefNorm S : ℝ) * ρ ^ (-(A.q : ℤ)) * u ^ A.logDeg) *
            ((B.rem : ℝ) * ρ ^ B.ord) := mul_le_mul hnA h2 (norm_nonneg _) (by positivity)
        _ = ((A.coefNorm S : ℝ) * (B.rem : ℝ)) * ρ ^ (B.ord - (A.q : ℤ)) * u ^ A.logDeg := by
            rw [sub_eq_add_neg, add_comm, zpow_add₀ hρ0.ne']; ring
        _ ≤ _ := term_le (mul_nonneg hcA hrB) hρ0 hρ1 hu ((min_le_right _ _).trans (min_le_left _ _))
              (by unfold logDeg at *; omega) hu'
    have T3 : ‖A.evalAt a ρ * B.evalAt b ρ - (A.mul S B).evalAt (mulArr A B (A.ea a) (B.ea b)) ρ‖ ≤
        (lam : ℝ) ^ lam * ((A.coefNorm S : ℝ) * (B.coefNorm S : ℝ)) * ρ ^ (Ee - 1) := by
      refine hT3.trans ?_
      have := term_le (mul_nonneg hcA hcB) hρ0 hρ1 hu (e := ((min A.minLen B.minLen : ℕ) : ℤ) - ((A.q + B.q : ℕ) : ℤ))
        (E := Ee) (d := lam) (lam := lam) (by refine (min_le_right _ _).trans ((min_le_right _ _).trans (le_of_eq ?_)); push_cast; ring) le_rfl hu'
      calc _ = (A.coefNorm S : ℝ) * (B.coefNorm S : ℝ) *
            ρ ^ (((min A.minLen B.minLen : ℕ) : ℤ) - ((A.q + B.q : ℕ) : ℤ)) * u ^ lam := by ring
        _ ≤ _ := this
    calc _ ≤ ‖(f ρ - A.evalAt a ρ) * g ρ‖ + ‖A.evalAt a ρ * (g ρ - B.evalAt b ρ)‖ +
          ‖A.evalAt a ρ * B.evalAt b ρ - (A.mul S B).evalAt (mulArr A B (A.ea a) (B.ea b)) ρ‖ :=
          (norm_add₃_le)
      _ ≤ _ := by linarith [T1, T2, T3]

/-! ### Derivatives -/

theorem hasDerivAt_mono (l : ℕ) (k : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun ρ : ℝ => (Real.log ρ : ℂ) ^ l * (ρ : ℂ) ^ k)
      ((l : ℂ) * (Real.log ρ : ℂ) ^ (l - 1) * (ρ : ℂ) ^ (k - 1) +
        (k : ℂ) * (Real.log ρ : ℂ) ^ l * (ρ : ℂ) ^ (k - 1)) ρ := by
  have hR : HasDerivAt (fun ρ : ℝ => (Real.log ρ) ^ l * ρ ^ k)
      ((l : ℝ) * (Real.log ρ) ^ (l - 1) * ρ⁻¹ * ρ ^ k + (Real.log ρ) ^ l * ((k : ℝ) * ρ ^ (k - 1))) ρ :=
    ((Real.hasDerivAt_log hρ.ne').pow l).mul (hasDerivAt_zpow k ρ (Or.inl hρ.ne'))
  have := hR.ofReal_comp
  convert this using 1
  · funext y; push_cast; rfl
  · have h1 : (ρ : ℂ) ^ (k - 1) = (ρ : ℂ)⁻¹ * (ρ : ℂ) ^ k := by
      rw [zpow_sub_one₀ (by exact_mod_cast hρ.ne')]; ring
    push_cast
    rw [h1]; ring

theorem hasDerivAt_evalRaw (q L N : ℕ) (c : ℕ → ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (evalRaw q L N c)
      (∑ l ∈ range L, ∑ i ∈ range N, c l i *
        ((l : ℂ) * (Real.log ρ : ℂ) ^ (l - 1) * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1) +
          (((i : ℤ) - (q : ℤ) : ℤ) : ℂ) * (Real.log ρ : ℂ) ^ l * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1))) ρ := by
  have hfun : evalRaw q L N c = fun ρ => ∑ l ∈ range L, ∑ i ∈ range N,
      c l i * ((Real.log ρ : ℂ) ^ l * (ρ : ℂ) ^ ((i : ℤ) - (q : ℤ))) := by
    funext ρ; unfold evalRaw
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  refine HasDerivAt.fun_sum fun l _ => ?_
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact (hasDerivAt_mono l ((i : ℤ) - (q : ℤ)) hρ).const_mul (c l i)

theorem deriv_regroup (q L N : ℕ) (c : ℕ → ℕ → ℂ) (hc : ∀ i, c L i = 0) (ρ : ℝ) :
    (∑ l ∈ range L, ∑ i ∈ range N, c l i *
        ((l : ℂ) * (Real.log ρ : ℂ) ^ (l - 1) * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1) +
          (((i : ℤ) - (q : ℤ) : ℤ) : ℂ) * (Real.log ρ : ℂ) ^ l * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1))) =
      evalRaw (q + 1) L N (fun m i => (((i : ℤ) - (q : ℤ) : ℤ) : ℂ) * c m i + ((m : ℂ) + 1) * c (m + 1) i) ρ := by
  have hexp : ∀ i : ℕ, ((i : ℤ) - (q : ℤ)) - 1 = (i : ℤ) - ((q + 1 : ℕ) : ℤ) := fun i => by push_cast; ring
  rw [evalRaw_add]
  have e1 : (∑ l ∈ range L, ∑ i ∈ range N, c l i *
        ((l : ℂ) * (Real.log ρ : ℂ) ^ (l - 1) * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1) +
          (((i : ℤ) - (q : ℤ) : ℤ) : ℂ) * (Real.log ρ : ℂ) ^ l * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1))) =
      (∑ l ∈ range L, ∑ i ∈ range N, c l i *
        ((l : ℂ) * (Real.log ρ : ℂ) ^ (l - 1) * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1))) +
      (∑ l ∈ range L, ∑ i ∈ range N, c l i *
        ((((i : ℤ) - (q : ℤ) : ℤ) : ℂ) * (Real.log ρ : ℂ) ^ l * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, add_comm]
  congr 1
  · unfold evalRaw
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hexp]; ring
  · have hshift : ∀ g : ℕ → ℂ, g 0 = 0 → g L = 0 → ∑ l ∈ range L, g l = ∑ m ∈ range L, g (m + 1) := by
      intro g h0 hL
      have a1 := Finset.sum_range_succ' g L
      have a2 := Finset.sum_range_succ g L
      rw [h0, hL] at *
      linear_combination a1 - a2
    rw [hshift (fun l => ∑ i ∈ range N, c l i *
        ((l : ℂ) * (Real.log ρ : ℂ) ^ (l - 1) * (ρ : ℂ) ^ (((i : ℤ) - (q : ℤ)) - 1))) (by simp) (by simp [hc])]
    unfold evalRaw
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hexp]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

theorem hasDerivAt_evalAt_aux (A : LogLaurent) (a : ℕ → ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (A.evalAt a)
      (evalRaw (A.q + 1) A.coeffs.length A.maxLen
        (fun m i => (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) * A.ea a m i + ((m : ℂ) + 1) * A.ea a (m + 1) i) ρ) ρ := by
  have hfun : A.evalAt a = evalRaw A.q A.coeffs.length A.maxLen (A.ea a) := by
    funext ρ; exact evalAt_eq_raw A a le_rfl (len_le_maxLen A) ρ
  rw [hfun, ← deriv_regroup A.q A.coeffs.length A.maxLen (A.ea a)
    (fun i => by simp [ea, len_ser_of_ge (le_refl A.coeffs.length)]) ρ]
  exact hasDerivAt_evalRaw A.q A.coeffs.length A.maxLen (A.ea a) hρ

theorem evalAt_deriv_eq (A : LogLaurent) (a : ℕ → ℕ → ℂ) (ρ : ℝ) :
    A.derivExplicit.evalAt (A.derivCoeff a) ρ =
      evalRaw (A.q + 1) A.coeffs.length A.maxLen
        (fun m i => (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) * A.ea a m i + ((m : ℂ) + 1) * A.ea a (m + 1) i) ρ := by
  have hD : A.derivExplicit.coeffs.length = A.coeffs.length := by simp [derivExplicit]
  have hlen : ∀ l, l < A.coeffs.length → (A.derivExplicit.ser l).len = A.maxLen := by
    intro l hl; rw [ser_of_lt (by rw [hD]; exact hl)]; simp [derivExplicit, BSeries.len]
  have hlen' : ∀ l, (A.derivExplicit.ser l).len ≤ A.maxLen := by
    intro l
    by_cases hl : l < A.coeffs.length
    · exact (hlen l hl).le
    · rw [len_ser_of_ge (by rw [hD]; omega)]; exact Nat.zero_le _
  rw [evalAt_eq_raw A.derivExplicit (A.derivCoeff a) hD.le hlen' ρ]
  show evalRaw (A.q + 1) _ _ _ ρ = _
  unfold evalRaw
  refine Finset.sum_congr rfl fun l hl => ?_
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hl' := Finset.mem_range.mp hl
  have hi' := Finset.mem_range.mp hi
  have : A.derivExplicit.ea (A.derivCoeff a) l i = (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) * A.ea a l i +
      ((l : ℂ) + 1) * A.ea a (l + 1) i := by
    simp [ea, hlen l hl', hi', derivCoeff]
  rw [this]

/-! ### The formal primitive: coefficient algebra -/

theorem primCoeff_zero_i (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m : ℕ) : A.primCoeff a m 0 = 0 := by
  simp [primCoeff]

theorem primCoeff_eq_ne (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m i : ℕ) (hi : i ≠ 0)
    (hs : (i : ℤ) - (A.q : ℤ) ≠ 0) :
    A.primCoeff a m i = ∑ l ∈ range A.coeffs.length, if m ≤ l then
      ((-1 : ℂ) ^ (l - m) * ((l.descFactorial (l - m) : ℕ) : ℂ) /
        (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) ^ (l - m + 1)) * A.ea a l (i - 1) else 0 := by
  simp only [primCoeff, if_neg hi, if_neg hs, Finset.sum_filter, ea]

theorem primCoeff_eq_zero (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m i : ℕ) (hi : i ≠ 0)
    (hs : (i : ℤ) - (A.q : ℤ) = 0) :
    A.primCoeff a m i = if 1 ≤ m then A.ea a (m - 1) (i - 1) / (m : ℂ) else 0 := by
  simp only [primCoeff, if_neg hi, if_pos hs, ea]

theorem ea_of_ge {A : LogLaurent} (a : ℕ → ℕ → ℂ) {l : ℕ} (h : A.coeffs.length ≤ l) (i : ℕ) :
    A.ea a l i = 0 := by simp [ea, len_ser_of_ge h]

theorem primCoeff_deriv (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m i : ℕ) :
    (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) * A.primCoeff a m i + ((m : ℂ) + 1) * A.primCoeff a (m + 1) i =
      if 1 ≤ i then A.ea a m (i - 1) else 0 := by
  by_cases hi : i = 0
  · subst hi; simp [primCoeff_zero_i]
  have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
  rw [if_pos hi1]
  by_cases hs : (i : ℤ) - (A.q : ℤ) = 0
  · rw [primCoeff_eq_zero A a (m + 1) i hi hs, hs]
    simp only [Int.cast_zero, zero_mul, zero_add, Nat.le_add_left, if_true, Nat.add_sub_cancel]
    push_cast
    field_simp
  · have hsC : (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [primCoeff_eq_ne A a m i hi hs, primCoeff_eq_ne A a (m + 1) i hi hs, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    have hz : A.ea a m (i - 1) = ∑ l ∈ range A.coeffs.length, if l = m then A.ea a l (i - 1) else 0 := by
      rw [Finset.sum_ite_eq' (range A.coeffs.length) m (fun l => A.ea a l (i - 1))]
      by_cases hm : m < A.coeffs.length
      · rw [if_pos (Finset.mem_range.mpr hm)]
      · rw [if_neg (by simpa using hm), ea_of_ge a (not_lt.mp hm)]
    rw [hz]
    refine Finset.sum_congr rfl fun l _ => ?_
    generalize (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) = s at hsC ⊢
    rcases lt_trichotomy l m with hlm | rfl | hlm
    · simp [not_le.mpr hlm, not_le.mpr (by omega : l < m + 1), hlm.ne]
    · simp only [le_refl, if_true, Nat.sub_self, pow_zero, Nat.descFactorial_zero, Nat.cast_one,
        zero_add, pow_one, show ¬ (l + 1 ≤ l) from by omega, if_false, mul_zero, add_zero]
      field_simp
    · obtain ⟨j, rfl⟩ : ∃ j, l = m + 1 + j := ⟨l - (m + 1), by omega⟩
      have e1 : m + 1 + j - m = j + 1 := by omega
      have e2 : m + 1 + j - (m + 1) = j := by omega
      have e3 : (m + 1 + j).descFactorial (j + 1) = (m + 1) * (m + 1 + j).descFactorial j := by
        rw [Nat.descFactorial_succ]; congr 1; omega
      simp only [show m ≤ m + 1 + j from by omega, show m + 1 ≤ m + 1 + j from by omega, if_true, e1, e2, e3,
        show m + 1 + j ≠ m from by omega, if_false]
      push_cast
      rw [pow_succ (-1 : ℂ) j]
      field_simp
      ring

theorem ea_of_len_le {A : LogLaurent} (a : ℕ → ℕ → ℂ) {l i : ℕ} (h : (A.ser l).len ≤ i) :
    A.ea a l i = 0 := by simp [ea, not_lt.mpr h]

theorem primCoeff_of_ge (A : LogLaurent) (a : ℕ → ℕ → ℂ) {m : ℕ} (hm : A.coeffs.length + 1 ≤ m) (i : ℕ) :
    A.primCoeff a m i = 0 := by
  by_cases hi : i = 0
  · subst hi; exact primCoeff_zero_i A a m
  by_cases hs : (i : ℤ) - (A.q : ℤ) = 0
  · rw [primCoeff_eq_zero A a m i hi hs]
    split_ifs
    · rw [ea_of_ge a (by omega)]; simp
    · rfl
  · rw [primCoeff_eq_ne A a m i hi hs]
    exact Finset.sum_eq_zero fun l hl => by
      have := Finset.mem_range.mp hl
      rw [if_neg (by omega)]

theorem primitive_len (A : LogLaurent) : A.primitiveFormal.coeffs.length = A.coeffs.length + 1 := by
  simp [primitiveFormal]

theorem primitive_q (A : LogLaurent) : A.primitiveFormal.q = A.q := rfl

theorem primitive_ser_len (A : LogLaurent) {m : ℕ} (hm : m < A.coeffs.length + 1) :
    (A.primitiveFormal.ser m).len = max (A.maxLen + 1) (A.q + 1) := by
  rw [ser_of_lt (by rw [primitive_len]; exact hm)]
  simp [primitiveFormal, BSeries.len]

theorem primitive_ea (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m i : ℕ) (hi : i < max (A.maxLen + 1) (A.q + 1)) :
    A.primitiveFormal.ea (A.primCoeff a) m i = A.primCoeff a m i := by
  by_cases hm : m < A.coeffs.length + 1
  · unfold ea; rw [primitive_ser_len A hm, if_pos hi]
  · rw [primCoeff_of_ge A a (by omega) i]
    exact ea_of_ge _ (by rw [primitive_len]; omega) i

theorem hasDerivAt_primitive_evalAt' (A : LogLaurent) (a : ℕ → ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (A.primitiveFormal.evalAt (A.primCoeff a)) (A.evalAt a ρ) ρ := by
  have h := hasDerivAt_evalAt_aux A.primitiveFormal (A.primCoeff a) hρ
  convert h using 1
  set P := A.primitiveFormal with hP
  set Nn := max (A.maxLen + 1) (A.q + 1) with hNn
  have hK : ∀ m i : ℕ, (((i : ℤ) - (P.q : ℤ) : ℤ) : ℂ) * P.ea (A.primCoeff a) m i +
      ((m : ℂ) + 1) * P.ea (A.primCoeff a) (m + 1) i = if 1 ≤ i then A.ea a m (i - 1) else 0 := by
    intro m i
    by_cases hi : i < Nn
    · rw [primitive_ea A a m i hi, primitive_ea A a (m + 1) i hi, primitive_q]
      exact primCoeff_deriv A a m i
    · have h1 : P.ea (A.primCoeff a) m i = 0 := by
        refine ea_of_len_le _ ?_
        by_cases hm : m < A.coeffs.length + 1
        · rw [primitive_ser_len A hm]; omega
        · rw [len_ser_of_ge (by rw [primitive_len]; omega)]; omega
      have h2 : P.ea (A.primCoeff a) (m + 1) i = 0 := by
        refine ea_of_len_le _ ?_
        by_cases hm : m + 1 < A.coeffs.length + 1
        · rw [primitive_ser_len A hm]; omega
        · rw [len_ser_of_ge (by rw [primitive_len]; omega)]; omega
      rw [h1, h2]
      simp only [mul_zero, add_zero]
      split_ifs with h3
      · exact (ea_of_len_le a (by have := len_le_maxLen A m; omega)).symm
      · rfl
  have hL := primitive_len A
  have hfun : (fun (m i : ℕ) => (((i : ℤ) - (P.q : ℤ) : ℤ) : ℂ) * P.ea (A.primCoeff a) m i +
      ((m : ℂ) + 1) * P.ea (A.primCoeff a) (m + 1) i) = fun (m i : ℕ) => if 1 ≤ i then A.ea a m (i - 1) else 0 := by
    funext m i; exact hK m i
  rw [hfun, hL, primitive_q]
  set n := A.maxLen + P.maxLen with hn
  have hPm : Nn ≤ P.maxLen := by
    have := len_le_maxLen P 0
    rw [primitive_ser_len A (by omega)] at this
    exact this
  have step1 : evalRaw (A.q + 1) (A.coeffs.length + 1) P.maxLen
      (fun (m i : ℕ) => if 1 ≤ i then A.ea a m (i - 1) else 0) ρ =
      evalRaw (A.q + 1) (A.coeffs.length + 1) (1 + n)
      (fun (m i : ℕ) => if 1 ≤ i then A.ea a m (i - 1) else 0) ρ := by
    refine evalRaw_congr_range (by omega) (fun l _ i hi => ?_) ρ
    split_ifs with h1
    · exact ea_of_len_le a (by have := len_le_maxLen A l; omega)
    · rfl
  rw [step1, evalRaw_shift A.q 1 (A.coeffs.length + 1) n (A.ea a) ρ]
  have step3 : evalRaw A.q (A.coeffs.length + 1) n (A.ea a) ρ = evalRaw A.q A.coeffs.length n (A.ea a) ρ := by
    unfold evalRaw
    rw [Finset.sum_range_succ]
    have : ∀ i, A.ea a A.coeffs.length i = 0 := fun i => ea_of_ge a le_rfl i
    simp [this]
  rw [step3, ← evalRaw_congr_range (q := A.q) (L := A.coeffs.length) (N := A.maxLen) (N' := n) (c := A.ea a) (by omega) (fun l _ i hi => ea_of_len_le a
    (by have := len_le_maxLen A l; omega)) ρ]
  exact (evalAt_eq_raw A a le_rfl (len_le_maxLen A) ρ)

/-! ### Soundness of the ball primitive -/

theorem divIntPow_sound {S : ℕ} (hS : 0 < S) {s : ℤ} (hs : s ≠ 0) (k : ℕ) {b : FBall} {z : ℂ}
    (h : b.Contains S z) : (divIntPow s k b).Contains S (z / (s : ℂ) ^ k) := by
  unfold divIntPow
  have hn : 0 < s.natAbs ^ k := pow_pos (Int.natAbs_pos.mpr hs) k
  have hnC : ((s.natAbs : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hs
  rcases Int.natAbs_eq s with h1 | h1
  · have hsC : (s : ℂ) = ((s.natAbs : ℕ) : ℂ) := by
      have := congrArg (Int.cast : ℤ → ℂ) h1
      simpa using this
    have hc : ¬ (s < 0 ∧ k % 2 = 1) := by
      rintro ⟨h2, _⟩
      rw [h1] at h2
      exact absurd h2 (not_lt.mpr (Int.natCast_nonneg _))
    rw [if_neg hc]
    have := FBall.scaleDiv_sound hS hn h
    rw [hsC]
    simpa using this
  · have hsC : (s : ℂ) = -((s.natAbs : ℕ) : ℂ) := by
      have := congrArg (Int.cast : ℤ → ℂ) h1
      simpa using this
    have hneg : s < 0 := by
      rcases lt_or_ge s 0 with h2 | h2
      · exact h2
      · exfalso
        have : (s.natAbs : ℤ) = 0 := by omega
        exact hs (by omega)
    by_cases hk : k % 2 = 1
    · rw [if_pos ⟨hneg, hk⟩]
      have := FBall.scaleDiv_sound hS hn (FBall.neg_sound h)
      rw [hsC, Odd.neg_pow (Nat.odd_iff.mpr hk)]
      push_cast at this
      rw [div_neg, ← neg_div]
      exact this
    · rw [if_neg (by tauto)]
      have := FBall.scaleDiv_sound hS hn h
      rw [hsC, Even.neg_pow (Nat.even_iff.mpr (by omega))]
      simpa using this

theorem primBall_eq_zero (A : LogLaurent) (m i : ℕ) (hi : i ≠ 0) (hs : (i : ℤ) - (A.q : ℤ) = 0) :
    A.primBall m i = if 1 ≤ m then FBall.scaleDiv m ((A.ser (m - 1)).get (i - 1)) else FBall.zero := by
  simp only [primBall, if_neg hi, if_pos hs]

theorem primBall_eq_ne (A : LogLaurent) (m i : ℕ) (hi : i ≠ 0) (hs : (i : ℤ) - (A.q : ℤ) ≠ 0) :
    A.primBall m i = (((List.range A.coeffs.length).filter (fun l => m ≤ l)).map fun l =>
      divIntPow ((i : ℤ) - (A.q : ℤ)) (l - m + 1)
        (FBall.mulInt ((-1) ^ (l - m) * ((l.descFactorial (l - m) : ℕ) : ℤ)) ((A.ser l).get (i - 1)))).foldl
      FBall.add FBall.zero := by
  simp only [primBall, if_neg hi, if_neg hs, List.foldl_map]

theorem primBall_sound {S : ℕ} (hS : 0 < S) {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.Enc S a) (m i : ℕ) :
    (A.primBall m i).Contains S (A.primCoeff a m i) := by
  have hE := encAll_ea h
  by_cases hi : i = 0
  · subst hi
    rw [primCoeff_zero_i]
    simpa [primBall] using FBall.zero_sound S
  by_cases hs : (i : ℤ) - (A.q : ℤ) = 0
  · rw [primBall_eq_zero A m i hi hs, primCoeff_eq_zero A a m i hi hs]
    by_cases hm : 1 ≤ m
    · simp only [if_pos hm]
      exact FBall.scaleDiv_sound hS (by omega) (hE (m - 1) (i - 1))
    · simp only [if_neg hm]; exact FBall.zero_sound S
  · rw [primBall_eq_ne A m i hi hs, primCoeff_eq_ne A a m i hi hs]
    have := BSeries.bsum_sound (S := S) ((List.range A.coeffs.length).filter (fun l => m ≤ l))
      (fun l => divIntPow ((i : ℤ) - (A.q : ℤ)) (l - m + 1)
        (FBall.mulInt ((-1) ^ (l - m) * ((l.descFactorial (l - m) : ℕ) : ℤ)) ((A.ser l).get (i - 1))))
      (fun l => ((-1 : ℂ) ^ (l - m) * ((l.descFactorial (l - m) : ℕ) : ℂ) /
        (((i : ℤ) - (A.q : ℤ) : ℤ) : ℂ) ^ (l - m + 1)) * A.ea a l (i - 1))
      (fun l _ => by
        have h1 := FBall.mulInt_sound (S := S) ((-1) ^ (l - m) * ((l.descFactorial (l - m) : ℕ) : ℤ)) (hE l (i - 1))
        have h2 := divIntPow_sound hS hs (l - m + 1) h1
        convert h2 using 1
        push_cast; ring)
    unfold BSeries.bsum at this
    rw [List.foldl_map] at *
    convert this using 1
    rw [sum_filter_map (fun l => m ≤ l), BSeries.list_sum_range]

theorem primCoeff_of_large (A : LogLaurent) (a : ℕ → ℕ → ℂ) (m : ℕ) {i : ℕ} (h1 : A.maxLen + 1 ≤ i)
    (h2 : A.q + 1 ≤ i) : A.primCoeff a m i = 0 := by
  have hi : i ≠ 0 := by omega
  have hs : (i : ℤ) - (A.q : ℤ) ≠ 0 := by omega
  rw [primCoeff_eq_ne A a m i hi hs]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [ea_of_len_le a (by have := len_le_maxLen A l; omega)]
  simp

/-- the coefficients of the formal primitive are enclosed by its balls (every index, with padding) -/
theorem primitiveFormal_encAll {S : ℕ} (hS : 0 < S) {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.Enc S a) :
    A.primitiveFormal.EncAll S (A.primCoeff a) := by
  intro m j
  by_cases hm : m < A.coeffs.length + 1
  · rw [ser_of_lt (by rw [primitive_len]; exact hm)]
    by_cases hj : j < max (A.maxLen + 1) (A.q + 1)
    · have : (A.primitiveFormal.coeffs[m]'(by rw [primitive_len]; exact hm)).get j = A.primBall m j := by
        have hj' : j < max A.maxLen A.q + 1 := by omega
        simp [primitiveFormal, BSeries.get, List.getD_eq_getElem?_getD, List.getElem?_range hj']
      rw [this]
      exact primBall_sound hS h m j
    · rw [BSeries.get_of_ge (by
        have := primitive_ser_len A hm
        rw [ser_of_lt (by rw [primitive_len]; exact hm)] at this
        omega)]
      rw [primCoeff_of_large A a m (by omega) (by omega)]
      exact FBall.zero_sound S
  · rw [ser_of_ge (by rw [primitive_len]; omega), BSeries.get_of_ge (by simp [BSeries.len]),
      primCoeff_of_ge A a (by omega) j]
    exact FBall.zero_sound S

theorem primitiveFormal_enc {S : ℕ} (hS : 0 < S) {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.Enc S a) :
    A.primitiveFormal.Enc S (A.primCoeff a) := (primitiveFormal_encAll hS h).enc

theorem valueAtOne_contains {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} (h : A.Enc S a) :
    A.valueAtOne.Contains S (A.evalAt a 1) := by
  have hb := BSeries.bsum_sound (S := S) (List.range (A.ser 0).len) (fun i => (A.ser 0).get i) (fun i => a 0 i)
    (fun i hi => h 0 i (List.mem_range.mp hi))
  rw [BSeries.list_sum_range] at hb
  have hev : A.evalAt a 1 = if 0 < A.coeffs.length then ∑ i ∈ range (A.ser 0).len, a 0 i else 0 := by
    unfold evalAt
    rcases Nat.eq_zero_or_pos A.coeffs.length with h0 | h0
    · simp [h0]
    · obtain ⟨k, hk⟩ : ∃ k, A.coeffs.length = k + 1 := ⟨A.coeffs.length - 1, by omega⟩
      rw [hk, Finset.sum_range_succ']
      simp [hk]
  unfold valueAtOne
  rw [hev]
  split_ifs with h0
  · exact hb
  · have : (A.ser 0).len = 0 := len_ser_of_ge (by omega)
    rw [this]
    simpa [BSeries.bsum] using FBall.zero_sound S

/-! ### The end constant and the remainder of a primitive -/

theorem addConst_q (P : LogLaurent) (c : FBall) : (P.addConst c).q = P.q := rfl

theorem addConst_length (P : LogLaurent) (c : FBall) : (P.addConst c).coeffs.length = P.coeffs.length := by
  simp [addConst]

theorem addConst_ser_pos (P : LogLaurent) (c : FBall) {l : ℕ} (hl : l ≠ 0) :
    (P.addConst c).ser l = P.ser l := by
  simp only [ser, addConst, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases P.coeffs[l]? <;> simp [hl]

theorem addConst_ser_zero (P : LogLaurent) (c : FBall) (h : 0 < P.coeffs.length) :
    (P.addConst c).ser 0 = ⟨(List.range (max (P.ser 0).len (P.q + 1))).map fun i =>
      if i = P.q then FBall.add ((P.ser 0).get i) c else (P.ser 0).get i⟩ := by
  cases hc : P.coeffs with
  | nil => rw [hc] at h; simp at h
  | cons B rest => simp [addConst, ser, hc]

theorem addConst_encAll {S : ℕ} {P : LogLaurent} {pc : ℕ → ℕ → ℂ} (h : P.EncAll S pc) (hP : 0 < P.coeffs.length)
    {c0 : FBall} {c : ℂ} (hc : c0.Contains S c) :
    (P.addConst c0).EncAll S (fun l i => pc l i + if l = 0 ∧ i = P.q then c else 0) := by
  intro l j
  by_cases hl : l = 0
  · subst hl
    rw [addConst_ser_zero P c0 hP]
    by_cases hj : j < max (P.ser 0).len (P.q + 1)
    · have : (BSeries.get ⟨(List.range (max (P.ser 0).len (P.q + 1))).map fun i =>
          if i = P.q then FBall.add ((P.ser 0).get i) c0 else (P.ser 0).get i⟩ j) =
          if j = P.q then FBall.add ((P.ser 0).get j) c0 else (P.ser 0).get j := by
        simp [BSeries.get, List.getD_eq_getElem?_getD, List.getElem?_range hj]
      rw [this]
      by_cases hjq : j = P.q
      · simp only [hjq, if_true, and_self]
        exact FBall.add_sound (h 0 P.q) hc
      · simp only [hjq, if_false, and_false, add_zero]
        exact h 0 j
    · rw [BSeries.get_of_ge (by simpa [BSeries.len] using hj)]
      have h1 : pc 0 j = 0 := h.vanish (by omega)
      have h2 : j ≠ P.q := by omega
      simp only [h1, h2, and_false, if_false, add_zero]
      exact FBall.zero_sound S
  · rw [addConst_ser_pos P c0 hl]
    simp only [hl, false_and, if_false, add_zero]
    exact h l j

theorem evalRaw_delta (q L N : ℕ) (c : ℂ) (hL : 0 < L) (hN : q < N) (ρ : ℝ) :
    evalRaw q L N (fun l i => if l = 0 ∧ i = q then c else 0) ρ = c := by
  unfold evalRaw
  rw [Finset.sum_eq_single 0]
  · simp [Finset.sum_ite_eq', hN]
  · intro l _ hl
    simp [hl]
  · intro h; exact absurd (Finset.mem_range.mpr hL) h

theorem evalAt_addConst {S : ℕ} {P : LogLaurent} {pc : ℕ → ℕ → ℂ} (h : P.EncAll S pc) (hP : 0 < P.coeffs.length)
    {c0 : FBall} {c : ℂ} (hc : c0.Contains S c) (ρ : ℝ) :
    (P.addConst c0).evalAt (fun l i => pc l i + if l = 0 ∧ i = P.q then c else 0) ρ = P.evalAt pc ρ + c := by
  have hE := addConst_encAll h hP hc
  have hN : ∀ l, ((P.addConst c0).ser l).len ≤ (P.addConst c0).maxLen + P.maxLen + P.q + 1 := fun l => by
    have := len_le_maxLen (P.addConst c0) l; omega
  rw [evalAt_eq_raw_of_encAll hE (le_of_eq (addConst_length P c0)) hN ρ, addConst_q]
  rw [evalRaw_add, evalRaw_delta _ _ _ _ hP (by omega)]
  have hN' : ∀ l, (P.ser l).len ≤ (P.addConst c0).maxLen + P.maxLen + P.q + 1 := fun l => by
    have := len_le_maxLen P l; omega
  rw [evalAt_eq_raw_of_encAll h le_rfl hN' ρ]

theorem primitive_remainder_bound {A : LogLaurent} {a : ℕ → ℕ → ℂ} {g G : ℝ → ℂ} {c : ℂ}
    (hord : 0 ≤ A.ord) (hrem : 0 ≤ A.rem) (hg : ContinuousOn g (Set.Ioc 0 1))
    (hAb : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖g ρ - A.evalAt a ρ‖ ≤ (A.rem : ℝ) * ρ ^ A.ord)
    (hGc : ContinuousOn G (Set.Ioc 0 1)) (hGd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (g ρ) ρ)
    (hlim : Tendsto (fun ρ : ℝ => G ρ - A.primitiveFormal.evalAt (A.primCoeff a) ρ) (𝓝[>] 0) (𝓝 c)) :
    ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖G ρ - (A.primitiveFormal.evalAt (A.primCoeff a) ρ + c)‖ ≤
      (A.rem : ℝ) / ((A.ord : ℝ) + 1) * ρ ^ (A.ord + 1) := by
  intro ρ hρ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.ord = n := ⟨A.ord.toNat, (Int.toNat_of_nonneg hord).symm⟩
  set Gf := A.primitiveFormal.evalAt (A.primCoeff a) with hGf
  have hGfd : ∀ t : ℝ, 0 < t → HasDerivAt Gf (A.evalAt a t) t := fun t ht =>
    hasDerivAt_primitive_evalAt' A a ht
  have hEc : ∀ t : ℝ, 0 < t → ContinuousAt (A.evalAt a) t := fun t ht =>
    (hasDerivAt_evalAt_aux A a ht).continuousAt
  set H : ℝ → ℂ := fun t => G t - Gf t - c with hH
  have key : ∀ δ : ℝ, 0 < δ → δ < ρ →
      ‖H ρ - H δ‖ ≤ (A.rem : ℝ) * ((ρ ^ (n + 1) - δ ^ (n + 1)) / ((n : ℝ) + 1)) := by
    intro δ hδ hδρ
    have hsub : Set.Icc δ ρ ⊆ Set.Ioc 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hρ.2]⟩
    have hRc : ContinuousOn (fun t => g t - A.evalAt a t) (Set.Icc δ ρ) := by
      refine (hg.mono hsub).sub fun t ht => ?_
      exact (hEc t (by linarith [ht.1])).continuousWithinAt
    have hHc : ContinuousOn H (Set.Icc δ ρ) := by
      refine ((hGc.mono hsub).sub fun t ht => ?_).sub continuousOn_const
      exact (hGfd t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδρ.le hHc
      (fun t ht => ((hGd t ⟨by linarith [ht.1], by linarith [ht.2, hρ.2]⟩).sub (hGfd t (by linarith [ht.1]))).sub_const c)
      (hRc.intervalIntegrable_of_Icc hδρ.le)
    rw [← hftc]
    have h1 : ∀ᵐ t ∂(volume : MeasureTheory.Measure ℝ), t ∈ Set.Ioc δ ρ →
        ‖g t - A.evalAt a t‖ ≤ (A.rem : ℝ) * t ^ n := Filter.Eventually.of_forall fun t ht => by
      have := hAb t ⟨by linarith [ht.1], by linarith [ht.2, hρ.2]⟩
      rwa [hn, zpow_natCast] at this
    have h2 : IntervalIntegrable (fun t : ℝ => (A.rem : ℝ) * t ^ n) MeasureTheory.volume δ ρ :=
      (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le hδρ.le h1 h2).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow]
  have hHδ : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have := hlim.sub_const c
    simpa [hH, hGf, sub_sub] using this
  have hT : Tendsto (fun δ => ‖H ρ - H δ‖) (𝓝[>] 0) (𝓝 ‖H ρ‖) := by
    have := ((tendsto_const_nhds (x := H ρ)).sub hHδ).norm
    simpa using this
  have hB : ‖H ρ‖ ≤ (A.rem : ℝ) * (ρ ^ (n + 1) / ((n : ℝ) + 1)) := by
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsGT hρ.1] with δ hδ
    refine (key δ hδ.1 hδ.2).trans ?_
    have : 0 ≤ δ ^ (n + 1) := by have := hδ.1; positivity
    have h2 : (ρ ^ (n + 1) - δ ^ (n + 1)) / ((n : ℝ) + 1) ≤ ρ ^ (n + 1) / ((n : ℝ) + 1) := by
      gcongr; linarith
    exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hrem)
  have e1 : G ρ - (Gf ρ + c) = H ρ := by simp [hH]; ring
  rw [e1]
  refine hB.trans (le_of_eq ?_)
  have : A.ord + 1 = ((n + 1 : ℕ) : ℤ) := by omega
  rw [this, zpow_natCast, hn]
  push_cast; ring

/-! ### The cut-off radius -/

/-- the chart radius of the cut-off `ε = c ρ^e` -/
noncomputable def cutR (e : ℕ) (c ε : ℝ) : ℝ := (ε / c) ^ ((e : ℝ)⁻¹)

theorem cutR_pos {e : ℕ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : 0 < cutR e c ε :=
  Real.rpow_pos_of_pos (div_pos hε hc) _

theorem cutR_inv {e : ℕ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    (cutR e c ε)⁻¹ = c ^ ((e : ℝ)⁻¹) * ((ε ^ ((e : ℝ)⁻¹))⁻¹) := by
  unfold cutR
  rw [Real.div_rpow hε.le hc.le, inv_div, div_eq_mul_inv]

theorem cutR_log {e : ℕ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Real.log (cutR e c ε) = (e : ℝ)⁻¹ * (Real.log ε - Real.log c) := by
  unfold cutR
  rw [Real.log_rpow (div_pos hε hc), Real.log_div hε.ne' hc.ne']

theorem cutR_tendsto {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) :
    Tendsto (cutR e c) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have he' : 0 < (e : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast he)
    have h1 : ContinuousAt (cutR e c) 0 :=
      ContinuousAt.rpow_const (f := fun x : ℝ => x / c) (by fun_prop) (Or.inr he'.le)
    have h2 : cutR e c 0 = 0 := by simp [cutR, Real.zero_rpow he'.ne']
    have h3 := h1.tendsto
    rw [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact cutR_pos hc hε

theorem tendsto_log_pow_mul_pow (m s : ℕ) (hs : 1 ≤ s) :
    Tendsto (fun x : ℝ => (Real.log x) ^ m * x ^ s) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul]
    have := (continuous_pow s).tendsto (0 : ℝ)
    rw [zero_pow (by omega)] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hr : 0 < (s : ℝ) / m := by positivity
    have h := (tendsto_log_mul_rpow_nhdsGT_zero hr).pow m
    simp only [zero_pow hm.ne'] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    rw [mul_pow, ← Real.rpow_natCast (x ^ ((s : ℝ) / m)) m, ← Real.rpow_mul hx0.le]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0), Real.rpow_natCast]

/-! ### The principal part as a bivariate polynomial -/

/-- evaluation of a polynomial in `log ε` (outer) with coefficients polynomials in `ε^{-1/e}` (inner) -/
noncomputable def evR (u z : ℂ) : Polynomial (Polynomial ℂ) →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom u) z

/-- `((Y - lc)/e)^m X^k` -/
noncomputable def monoP (lcC eC : ℂ) (m k : ℕ) : Polynomial (Polynomial ℂ) :=
  ((Polynomial.X - Polynomial.C (Polynomial.C lcC)) * Polynomial.C (Polynomial.C eC⁻¹)) ^ m *
    Polynomial.C (Polynomial.X ^ k)

theorem evR_X (u z : ℂ) : evR u z Polynomial.X = z := by simp [evR]
theorem evR_CC (u z a : ℂ) : evR u z (Polynomial.C (Polynomial.C a)) = a := by simp [evR]
theorem evR_CX (u z : ℂ) : evR u z (Polynomial.C Polynomial.X) = u := by simp [evR]

theorem evR_monoP (u z lcC eC : ℂ) (m k : ℕ) :
    evR u z (monoP lcC eC m k) = ((z - lcC) * eC⁻¹) ^ m * u ^ k := by
  simp only [monoP, map_mul, map_pow, map_sub, evR_X, evR_CC, evR_CX]

/-- the polynomial part of the formal primitive at the cut-off radius -/
noncomputable def polyP (A : LogLaurent) (a : ℕ → ℕ → ℂ) (e : ℕ) (c : ℝ) : Polynomial (Polynomial ℂ) :=
  ∑ m ∈ range (A.coeffs.length + 1), ∑ i ∈ range (A.q + 1),
    Polynomial.C (Polynomial.C (A.primCoeff a m i * (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ (A.q - i))) *
      monoP (Real.log c : ℂ) (e : ℂ) m (A.q - i)

theorem evR_polyP (A : LogLaurent) (a : ℕ → ℕ → ℂ) (e : ℕ) (c : ℝ) (u z : ℂ) :
    evR u z (polyP A a e c) = ∑ m ∈ range (A.coeffs.length + 1), ∑ i ∈ range (A.q + 1),
      A.primCoeff a m i * (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ (A.q - i) *
        (((z - (Real.log c : ℂ)) * (e : ℂ)⁻¹) ^ m * u ^ (A.q - i)) := by
  simp only [polyP, map_sum, map_mul, evR_monoP, evR_CC]

theorem gf_poly (A : LogLaurent) (a : ℕ → ℕ → ℂ) {e : ℕ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∑ m ∈ range (A.coeffs.length + 1), (Real.log (cutR e c ε) : ℂ) ^ m *
      ∑ i ∈ range (A.q + 1), A.primCoeff a m i * ((cutR e c ε : ℝ) : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) =
    evR (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) (Complex.log (ε : ℂ)) (polyP A a e c) := by
  rw [evR_polyP]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ A.q := by have := Finset.mem_range.mp hi; omega
  have hlog : (Real.log (cutR e c ε) : ℂ) = (Complex.log (ε : ℂ) - (Real.log c : ℂ)) * (e : ℂ)⁻¹ := by
    rw [cutR_log hc hε]; push_cast; rw [← Complex.ofReal_log hε.le]; ring
  have hδ : ((cutR e c ε : ℝ) : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) =
      (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ (A.q - i) * (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) ^ (A.q - i) := by
    have h1 : (i : ℤ) - (A.q : ℤ) = -((A.q - i : ℕ) : ℤ) := by omega
    rw [h1, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
    congr 1
    rw [← Complex.ofReal_inv, cutR_inv hc hε]
    push_cast; rfl
  rw [hlog, hδ]
  ring

theorem gf_tail (A : LogLaurent) (a : ℕ → ℕ → ℂ) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ => ∑ m ∈ range (A.coeffs.length + 1), (Real.log (cutR e c ε) : ℂ) ^ m *
      ∑ j ∈ range (max (A.maxLen + 1) (A.q + 1) - (A.q + 1)),
        A.primCoeff a m (A.q + 1 + j) * ((cutR e c ε : ℝ) : ℂ) ^ (((A.q + 1 + j : ℕ) : ℤ) - (A.q : ℤ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hterm : ∀ m j : ℕ, Tendsto (fun ε : ℝ => (Real.log (cutR e c ε) : ℂ) ^ m *
      (A.primCoeff a m (A.q + 1 + j) * ((cutR e c ε : ℝ) : ℂ) ^ (((A.q + 1 + j : ℕ) : ℤ) - (A.q : ℤ))))
      (𝓝[>] 0) (𝓝 0) := by
    intro m j
    have h1 := (tendsto_log_pow_mul_pow m (j + 1) (by omega)).comp (cutR_tendsto he hc)
    have h2 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
    have h3 := h2.const_mul (A.primCoeff a m (A.q + 1 + j))
    rw [Complex.ofReal_zero, mul_zero] at h3
    refine Tendsto.congr (fun ε => ?_) h3
    have e1 : ((A.q + 1 + j : ℕ) : ℤ) - (A.q : ℤ) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [Function.comp, e1, zpow_natCast]
    push_cast
    ring
  have h := tendsto_finsetSum (range (A.coeffs.length + 1)) fun m _ =>
    tendsto_finsetSum (range (max (A.maxLen + 1) (A.q + 1) - (A.q + 1))) fun j _ => hterm m j
  simp only [Finset.sum_const_zero] at h
  exact Tendsto.congr (fun ε => Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm) h

theorem evR_zero_apply (P : Polynomial (Polynomial ℂ)) : evR 0 0 P = (P.coeff 0).coeff 0 := by
  simp [evR, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]

theorem polyP_const (A : LogLaurent) (a : ℕ → ℕ → ℂ) (e : ℕ) (c : ℝ) :
    ((polyP A a e c).coeff 0).coeff 0 =
      ∑ m ∈ range (A.coeffs.length + 1), A.primCoeff a m A.q * (-(Real.log c : ℂ) / (e : ℂ)) ^ m := by
  rw [← evR_zero_apply, evR_polyP]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single A.q]
  · simp [div_eq_mul_inv]
  · intro i hi hne
    have : i < A.q := by have := Finset.mem_range.mp hi; omega
    simp [Nat.sub_ne_zero_of_lt this]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem hasFPLog_of_poly {e : ℕ} {I : ℝ → ℂ} {Q' : Polynomial (Polynomial ℂ)} {L : ℂ}
    (h0 : (Q'.coeff 0).coeff 0 = 0)
    (h : Tendsto (fun ε : ℝ => I ε - evR (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) (Complex.log (ε : ℂ)) Q')
      (𝓝[>] 0) (𝓝 L)) :
    ∃ Q : List (Polynomial ℂ), HasFinitePartLogE e I Q L := by
  refine ⟨(List.range (Q'.natDegree + 1)).map Q'.coeff, ?_, ?_⟩
  · simpa [List.range_succ_eq_map] using h0
  · refine h.congr fun ε => ?_
    congr 1
    simp only [evR, Polynomial.coe_eval₂RingHom]
    rw [Polynomial.eval₂_eq_sum_range, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp hl, mul_comm]

theorem evalAt_one (A : LogLaurent) (a : ℕ → ℕ → ℂ) :
    A.evalAt a 1 = if 0 < A.coeffs.length then ∑ i ∈ range (A.ser 0).len, a 0 i else 0 := by
  unfold evalAt
  rcases Nat.eq_zero_or_pos A.coeffs.length with h0 | h0
  · simp [h0]
  · obtain ⟨k, hk⟩ : ∃ k, A.coeffs.length = k + 1 := ⟨A.coeffs.length - 1, by omega⟩
    rw [hk, Finset.sum_range_succ']
    simp [hk]

theorem intervalIntegrable_of_cont_bdd {R : ℝ → ℂ} (hc : ContinuousOn R (Set.Ioc 0 1)) {M : ℝ}
    (hb : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖R t‖ ≤ M) : IntervalIntegrable R MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine MeasureTheory.Integrable.mono' (g := fun _ => M) (MeasureTheory.integrable_const M)
    (hc.aestronglyMeasurable measurableSet_Ioc) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall hb

/-- the coefficient part of the finite part: constant term of the formal primitive at the cut minus the
constant monomial in the cut-off variable -/
noncomputable def fpCoeff (A : LogLaurent) (a : ℕ → ℕ → ℂ) (e : ℕ) (c : ℝ) : ℂ :=
  (∑ i ∈ range (A.primitiveFormal.ser 0).len, A.primCoeff a 0 i) -
    ∑ m ∈ range (A.coeffs.length + 1), A.primCoeff a m A.q * (-(Real.log c : ℂ) / (e : ℂ)) ^ m

/-- the remainder integral -/
noncomputable def fpRem (A : LogLaurent) (a : ℕ → ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (g t - A.evalAt a t)

end LogLaurent

/-- the cut-off relation `ε = c ρ^e`: `I(ε)` is the integral of the chart-radius integrand from the cut-off
radius `ρ_ε` to the hand-off `ρ = 1`. -/
def CutoffIntegral (e : ℕ) (c : ℝ) (I g : ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < c → I ε = ∫ ρ in ((ε / c) ^ ((e : ℝ)⁻¹))..1, g ρ

namespace LogLaurent

theorem evalAt_contAt (A : LogLaurent) (a : ℕ → ℕ → ℂ) {t : ℝ} (ht : 0 < t) : ContinuousAt (A.evalAt a) t :=
  (hasDerivAt_evalAt_aux A a ht).continuousAt

theorem R_facts {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} {g : ℝ → ℂ} (hg : A.RepresentsBy S a g)
    {n : ℕ} (hn : A.ord = n) :
    ContinuousOn (fun t => g t - A.evalAt a t) (Set.Ioc 0 1) ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t - A.evalAt a t‖ ≤ (A.rem : ℝ) * t ^ n := by
  obtain ⟨hEnc, hrem0, hgc, hb⟩ := hg
  refine ⟨hgc.sub fun t ht => (evalAt_contAt A a ht.1).continuousWithinAt, fun t ht => ?_⟩
  have := hb t ht
  rwa [hn, zpow_natCast] at this

theorem fpRem_norm_le {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} {g : ℝ → ℂ} (hg : A.RepresentsBy S a g)
    (hord : 0 ≤ A.ord) : ‖fpRem A a g‖ ≤ (A.rem : ℝ) / ((A.ord : ℝ) + 1) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.ord = n := ⟨A.ord.toNat, (Int.toNat_of_nonneg hord).symm⟩
  obtain ⟨hc, hb⟩ := R_facts hg hn
  have h1 : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ‖g t - A.evalAt a t‖ ≤ (A.rem : ℝ) * t ^ n := Filter.Eventually.of_forall fun t ht => hb t (by
        simpa [Set.uIoc_of_le zero_le_one] using ht)
  have h2 : IntervalIntegrable (fun t : ℝ => (A.rem : ℝ) * t ^ n) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one h1 h2).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow, hn]
  push_cast
  simp [div_eq_mul_inv]

theorem finitePartBall_contains_L {S : ℕ} (hS : 0 < S) {A : LogLaurent} {a : ℕ → ℕ → ℂ} {g : ℝ → ℂ}
    (hgb : A.RepresentsBy S a g) (hord : 0 ≤ A.ord) {e : ℕ} (he : 0 < e) {c : ℝ} {lc : FBall}
    (hlc : lc.Contains S (Real.log c)) :
    (A.finitePartBall S e lc).Contains S (fpCoeff A a e c + fpRem A a g) := by
  have hPE := primitiveFormal_encAll hS hgb.1
  have hP : 0 < A.primitiveFormal.coeffs.length := by rw [primitive_len]; omega
  -- value at the cut
  have hv := valueAtOne_contains (primitiveFormal_enc hS hgb.1)
  rw [evalAt_one, if_pos hP] at hv
  -- constant monomial
  have hlc' : (FBall.neg lc).Contains S (-(Real.log c : ℂ)) := FBall.neg_sound hlc
  have hdiv := FBall.scaleDiv_sound hS he hlc'
  have hce := BSeries.bsum_sound (S := S) (List.range (A.coeffs.length + 1))
    (fun l => FBall.mul S ((A.primitiveFormal.ser l).get A.primitiveFormal.q)
      (FBall.pow S (FBall.scaleDiv e (FBall.neg lc)) l))
    (fun l => A.primCoeff a l A.q * (-(Real.log c : ℂ) / (e : ℂ)) ^ l)
    (fun l _ => FBall.mul_sound hS (hPE l A.q) (FBall.pow_sound hS hdiv l))
  rw [BSeries.list_sum_range] at hce
  have hceps : (A.primitiveFormal.constEps S e lc).Contains S
      (∑ m ∈ range (A.coeffs.length + 1), A.primCoeff a m A.q * (-(Real.log c : ℂ) / (e : ℂ)) ^ m) := by
    unfold constEps
    rw [primitive_len]
    exact hce
  -- remainder ball
  have hrem : (⟨0, 0, ⌈(S : ℚ) * (A.rem / ((A.ord + 1 : ℤ) : ℚ))⌉₊⟩ : FBall).Contains S (fpRem A a g) := by
    have hn := fpRem_norm_le hgb hord
    unfold FBall.Contains
    have hS' : (0 : ℝ) < S := by exact_mod_cast hS
    have hcen : (⟨0, 0, ⌈(S : ℚ) * (A.rem / ((A.ord + 1 : ℤ) : ℚ))⌉₊⟩ : FBall).cen S = 0 := by
      apply Complex.ext <;> simp [FBall.cen]
    rw [hcen, sub_zero]
    refine hn.trans ?_
    have h1 : (S : ℚ) * (A.rem / ((A.ord + 1 : ℤ) : ℚ)) ≤ (⌈(S : ℚ) * (A.rem / ((A.ord + 1 : ℤ) : ℚ))⌉₊ : ℚ) :=
      Nat.le_ceil _
    have hx : (((A.rem / ((A.ord + 1 : ℤ) : ℚ) : ℚ)) : ℝ) = (A.rem : ℝ) / ((A.ord : ℝ) + 1) := by push_cast; ring
    have h2 : (S : ℝ) * (((A.rem / ((A.ord + 1 : ℤ) : ℚ) : ℚ)) : ℝ) ≤
        ((⌈(S : ℚ) * (A.rem / ((A.ord + 1 : ℤ) : ℚ))⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hx] at h2
    rw [le_div_iff₀ hS']
    linarith
  have hfin := FBall.add_sound (FBall.sub_sound hv hceps) hrem
  have hLeq : fpCoeff A a e c + fpRem A a g =
      (∑ i ∈ range (A.primitiveFormal.ser 0).len, A.primCoeff a 0 i -
        ∑ m ∈ range (A.coeffs.length + 1), A.primCoeff a m A.q * (-(Real.log c : ℂ) / (e : ℂ)) ^ m) +
        fpRem A a g := rfl
  rw [hLeq]
  exact hfin

theorem finitePart_tendsto {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} {g : ℝ → ℂ}
    (hg : A.RepresentsBy S a g) (hord : 0 ≤ A.ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {I : ℝ → ℂ} (hI : CutoffIntegral e c I g) :
    Tendsto (fun ε : ℝ => I ε - evR (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) (Complex.log (ε : ℂ))
      (-polyP A a e c + Polynomial.C (Polynomial.C (((polyP A a e c).coeff 0).coeff 0))))
      (𝓝[>] 0) (𝓝 (fpCoeff A a e c + fpRem A a g)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.ord = n := ⟨A.ord.toNat, (Int.toNat_of_nonneg hord).symm⟩
  obtain ⟨hRc, hRb⟩ := R_facts hg hn
  set R : ℝ → ℂ := fun t => g t - A.evalAt a t with hR
  have hRint : IntervalIntegrable R MeasureTheory.volume 0 1 :=
    intervalIntegrable_of_cont_bdd hRc (M := (A.rem : ℝ)) fun t ht => by
      refine (hRb t ht).trans ?_
      have : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have h0 : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hg.2.1
      nlinarith
  set P := A.primitiveFormal with hP
  set Gf := P.evalAt (A.primCoeff a) with hGf
  have hGfd : ∀ t : ℝ, 0 < t → HasDerivAt Gf (A.evalAt a t) t := fun t ht =>
    hasDerivAt_primitive_evalAt' A a ht
  have hgc := hg.2.2.1
  -- the integral identity
  have hident : ∀ ε : ℝ, 0 < ε → ε < c →
      I ε = (Gf 1 - Gf (cutR e c ε)) + ((∫ t in (0 : ℝ)..1, R t) - ∫ t in (0 : ℝ)..(cutR e c ε), R t) := by
    intro ε hε hεc
    have hδ0 := cutR_pos (e := e) hc hε
    have hδ1 : cutR e c ε < 1 := by
      unfold cutR
      exact Real.rpow_lt_one (div_pos hε hc).le ((div_lt_one hc).mpr hεc) (inv_pos.mpr (by exact_mod_cast he))
    set δ := cutR e c ε with hδ
    have hsub : Set.uIcc δ 1 ⊆ Set.Ioc 0 1 := by
      rw [Set.uIcc_of_le hδ1.le]; exact fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have hEint : IntervalIntegrable (A.evalAt a) MeasureTheory.volume δ 1 :=
      ContinuousOn.intervalIntegrable fun t ht => (evalAt_contAt A a (hsub ht).1).continuousWithinAt
    have hRint1 : IntervalIntegrable R MeasureTheory.volume δ 1 :=
      hRint.mono_set (by rw [Set.uIcc_of_le hδ1.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hδ0.le le_rfl)
    have hRint0 : IntervalIntegrable R MeasureTheory.volume 0 δ :=
      hRint.mono_set (by rw [Set.uIcc_of_le hδ0.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl hδ1.le)
    have h1 : ∫ ρ in δ..1, g ρ = ∫ ρ in δ..1, (A.evalAt a ρ + R ρ) := by
      congr 1; funext t; simp [hR]
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Gf) (f' := A.evalAt a)
      (fun t ht => hGfd t (hsub ht).1) hEint
    have h3 := intervalIntegral.integral_add_adjacent_intervals hRint0 hRint1
    rw [hI ε hε hεc]
    show ∫ ρ in δ..1, g ρ = _
    rw [h1, intervalIntegral.integral_add hEint hRint1, h2, ← h3]
    ring
  -- decomposition of the formal primitive at the cut-off radius
  have hsplit : ∀ f : ℕ → ℂ, ∑ i ∈ range (max (A.maxLen + 1) (A.q + 1)), f i =
      ∑ i ∈ range (A.q + 1), f i + ∑ j ∈ range (max (A.maxLen + 1) (A.q + 1) - (A.q + 1)), f (A.q + 1 + j) := by
    intro f
    conv_lhs => rw [show max (A.maxLen + 1) (A.q + 1) = (A.q + 1) + (max (A.maxLen + 1) (A.q + 1) - (A.q + 1)) by omega]
    exact Finset.sum_range_add f _ _
  have hdecomp : ∀ δ : ℝ, Gf δ =
      (∑ m ∈ range (A.coeffs.length + 1), (Real.log δ : ℂ) ^ m *
        ∑ i ∈ range (A.q + 1), A.primCoeff a m i * (δ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))) +
      ∑ m ∈ range (A.coeffs.length + 1), (Real.log δ : ℂ) ^ m *
        ∑ j ∈ range (max (A.maxLen + 1) (A.q + 1) - (A.q + 1)),
          A.primCoeff a m (A.q + 1 + j) * (δ : ℂ) ^ (((A.q + 1 + j : ℕ) : ℤ) - (A.q : ℤ)) := by
    intro δ
    rw [← Finset.sum_add_distrib]
    show ∑ m ∈ range P.coeffs.length, _ = _
    rw [hP, primitive_len]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← mul_add]
    congr 1
    have hlen := primitive_ser_len A (Finset.mem_range.mp hm)
    show ∑ i ∈ range (P.ser m).len, _ = _
    rw [hP, hlen, hsplit]
    rfl
  have hTailT := gf_tail A a he hc
  -- the remainder near 0
  have herr : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..δ, R t) (𝓝[>] 0) (𝓝 0) := by
    have hrem0 : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hg.2.1
    refine squeeze_zero_norm' ?_ (a := fun δ : ℝ => (A.rem : ℝ) * δ) ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (f := R) (C := (A.rem : ℝ))
        (fun x hx => by
          rw [Set.uIoc_of_le hδ.1.le] at hx
          have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hδ.2.le⟩
          refine (hRb x hx').trans ?_
          have : x ^ n ≤ 1 := pow_le_one₀ hx'.1.le hx'.2
          nlinarith)
      rwa [sub_zero, abs_of_pos hδ.1] at hbd
    · have hc2 : Continuous (fun δ : ℝ => (A.rem : ℝ) * δ) := by fun_prop
      have := hc2.tendsto (0 : ℝ)
      simpa using this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have herrT := herr.comp (cutR_tendsto he hc)
  set pp := polyP A a e c with hpp
  set k0 := (pp.coeff 0).coeff 0 with hk0
  have hQ : ∀ u z : ℂ, evR u z (-pp + Polynomial.C (Polynomial.C k0)) = -(evR u z pp) + k0 := by
    intro u z; simp [evR_CC]
  have hL : fpCoeff A a e c + fpRem A a g = (Gf 1 - k0) + ∫ t in (0 : ℝ)..1, R t := by
    have h1 : Gf 1 = ∑ i ∈ range (A.primitiveFormal.ser 0).len, A.primCoeff a 0 i := by
      rw [hGf, hP, evalAt_one, if_pos (by rw [primitive_len]; omega)]
    unfold fpCoeff fpRem
    rw [hk0, hpp, polyP_const, h1]
  have hlim := (tendsto_const_nhds (x := (Gf 1 - k0) + ∫ t in (0 : ℝ)..1, R t)).sub
    (hTailT.add herrT)
  rw [add_zero, sub_zero, ← hL] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
  rw [hL, hQ, hident ε hε.1 hε.2, hdecomp (cutR e c ε), gf_poly A a hc hε.1]
  simp only [Function.comp]
  ring

theorem finitePart_explicit {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} {g : ℝ → ℂ}
    (hg : A.RepresentsBy S a g) (hord : 0 ≤ A.ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {I : ℝ → ℂ} (hI : CutoffIntegral e c I g) :
    ∃ Q : List (Polynomial ℂ), HasFinitePartLogE e I Q (fpCoeff A a e c + fpRem A a g) :=
  hasFPLog_of_poly (by simp [Polynomial.coeff_add, Polynomial.coeff_neg])
    (finitePart_tendsto hg hord he hc hI)

/-! ### The simple (`HasFinitePartE`) form -/

/-- a ball is exactly zero -/
def zeroBall (b : FBall) : Prop := b.re = 0 ∧ b.im = 0 ∧ b.rad = 0

instance : DecidablePred zeroBall := fun b => by unfold zeroBall; infer_instance

/-- computed Boolean: the formal primitive has exactly vanishing logarithm coefficients except the single
`log ρ · ρ^0` monomial (so the finite part is in the `HasFinitePartE` form: one `log ε`, constant coefficient) -/
def logFreeCheck (A : LogLaurent) : Bool :=
  (List.range (A.coeffs.length + 1)).all fun m =>
    (decide (m < 1) || (List.range A.q).all fun i => decide (zeroBall ((A.primitiveFormal.ser m).get i))) &&
    (decide (m < 2) || decide (zeroBall ((A.primitiveFormal.ser m).get A.q)))

theorem zeroBall_contains {S : ℕ} {b : FBall} (hb : zeroBall b) {z : ℂ} (h : b.Contains S z) : z = 0 := by
  obtain ⟨r, i, d⟩ := b
  obtain ⟨h1, h2, h3⟩ := hb
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact FBall.zero_contains h

theorem logFreeCheck_sound {S : ℕ} (hS : 0 < S) {A : LogLaurent} {a : ℕ → ℕ → ℂ} (hchk : A.logFreeCheck = true)
    (h : A.Enc S a) :
    (∀ m i, 1 ≤ m → i < A.q → A.primCoeff a m i = 0) ∧ (∀ m, 2 ≤ m → A.primCoeff a m A.q = 0) := by
  have hPE := primitiveFormal_encAll hS h
  unfold logFreeCheck at hchk
  rw [List.all_eq_true] at hchk
  refine ⟨fun m i hm hi => ?_, fun m hm => ?_⟩
  · by_cases hmL : m < A.coeffs.length + 1
    · have := hchk m (List.mem_range.mpr hmL)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
      rcases this.1 with h1 | h1
      · omega
      · exact zeroBall_contains (h1 i hi) (hPE m i)
    · exact primCoeff_of_ge A a (by omega) i
  · by_cases hmL : m < A.coeffs.length + 1
    · have := hchk m (List.mem_range.mpr hmL)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
      rcases this.2 with h1 | h1
      · omega
      · exact zeroBall_contains h1 (hPE m A.q)
    · exact primCoeff_of_ge A a (by omega) A.q

theorem sum_collapse (L1 : ℕ) (H : ℕ → ℂ) (h2 : ∀ m, 2 ≤ m → H m = 0) (hL : ∀ m, L1 ≤ m → H m = 0) :
    ∑ m ∈ range L1, H m = H 0 + H 1 := by
  have e1 : ∑ m ∈ range L1, H m = ∑ m ∈ range (L1 + 2), H m :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun m _ hm => hL m (by simpa using hm)
  rw [e1, Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∑ m ∈ range L1, H (m + 1 + 1) = 0 := Finset.sum_eq_zero fun m _ => h2 _ (by omega)
  rw [this]; ring

/-- the polynomial part in the simple form -/
noncomputable def simpleP (A : LogLaurent) (a : ℕ → ℕ → ℂ) (e : ℕ) (c : ℝ) : Polynomial ℂ :=
  -(∑ i ∈ range A.q, Polynomial.C (A.primCoeff a 0 i * (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ (A.q - i)) *
    Polynomial.X ^ (A.q - i))

theorem evR_Q_simple (A : LogLaurent) (a : ℕ → ℕ → ℂ) (e : ℕ) (c : ℝ)
    (h1 : ∀ m i, 1 ≤ m → i < A.q → A.primCoeff a m i = 0) (h2 : ∀ m, 2 ≤ m → A.primCoeff a m A.q = 0)
    (u z : ℂ) :
    evR u z (-polyP A a e c + Polynomial.C (Polynomial.C (((polyP A a e c).coeff 0).coeff 0))) =
      (simpleP A a e c).eval u + (-(A.primCoeff a 1 A.q * (e : ℂ)⁻¹)) * z := by
  have hz : ∀ m, A.coeffs.length + 1 ≤ m → ∀ i, A.primCoeff a m i = 0 := fun m hm i => primCoeff_of_ge A a hm i
  rw [map_add, map_neg, evR_CC, polyP_const, evR_polyP]
  set κ : ℂ := (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) with hκ
  have hF : ∀ m, ∑ i ∈ range (A.q + 1), A.primCoeff a m i * κ ^ (A.q - i) *
      (((z - (Real.log c : ℂ)) * (e : ℂ)⁻¹) ^ m * u ^ (A.q - i)) =
      if m = 0 then ∑ i ∈ range A.q, A.primCoeff a 0 i * κ ^ (A.q - i) * u ^ (A.q - i) + A.primCoeff a 0 A.q
      else if m = 1 then A.primCoeff a 1 A.q * ((z - (Real.log c : ℂ)) * (e : ℂ)⁻¹) else 0 := by
    intro m
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp
      · have : ∑ i ∈ range A.q, A.primCoeff a 1 i * κ ^ (A.q - i) *
            (((z - (Real.log c : ℂ)) * (e : ℂ)⁻¹) ^ 1 * u ^ (A.q - i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [h1 1 i le_rfl (Finset.mem_range.mp hi)]; ring
        rw [this]; simp
    · have : ∑ i ∈ range A.q, A.primCoeff a m i * κ ^ (A.q - i) *
          (((z - (Real.log c : ℂ)) * (e : ℂ)⁻¹) ^ m * u ^ (A.q - i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [h1 m i (by omega) (Finset.mem_range.mp hi)]; ring
      rw [this, h2 m hm, if_neg (by omega), if_neg (by omega)]; ring
  have hS1 := sum_collapse (A.coeffs.length + 1) (fun m => ∑ i ∈ range (A.q + 1),
      A.primCoeff a m i * κ ^ (A.q - i) * (((z - (Real.log c : ℂ)) * (e : ℂ)⁻¹) ^ m * u ^ (A.q - i)))
    (fun m hm => by rw [hF m, if_neg (by omega), if_neg (by omega)]) (fun m hm => Finset.sum_eq_zero fun i _ => by rw [hz m hm i]; ring)
  have hS2 := sum_collapse (A.coeffs.length + 1) (fun m => A.primCoeff a m A.q * (-(Real.log c : ℂ) / (e : ℂ)) ^ m)
    (fun m hm => by simp [h2 m hm]) (fun m hm => by simp [hz m hm])
  rw [hS1, hS2, hF 0, hF 1]
  simp only [simpleP, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp [hκ, div_eq_mul_inv]
  ring

/-! ### Reciprocal -/

theorem exists_invSeq (a : ℕ → ℂ) (h : a 0 ≠ 0) :
    ∃ b : ℕ → ℂ, ∀ k, BSeries.seqMul a b k = if k = 0 then 1 else 0 := by
  refine ⟨fun k => PowerSeries.coeff k (PowerSeries.mk a)⁻¹, fun k => ?_⟩
  have h1 : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by simpa using h
  have h2 := congrArg (PowerSeries.coeff k) (PowerSeries.mul_inv_cancel _ h1)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simpa [BSeries.seqMul] using h2

theorem inv?_ne_zero {S : ℕ} (hS : 0 < S) {Bt I : BSeries} {b : ℕ → ℂ} (hb : Bt.Contains S b)
    (h : BSeries.inv? S Bt = some I) : b 0 ≠ 0 := by
  unfold BSeries.inv? at h
  cases hh : Bt.coeffs.head? with
  | none => rw [hh] at h; simp at h
  | some a0 =>
    rw [hh] at h
    dsimp only at h
    cases hi : FBall.inv? S a0 with
    | none => rw [hi] at h; simp at h
    | some i0 =>
      have hlen : 0 < Bt.len := by
        cases hc : Bt.coeffs with
        | nil => rw [hc] at hh; simp at hh
        | cons x t => simp [BSeries.len, hc]
      have hg : Bt.get 0 = a0 := by
        cases hc : Bt.coeffs with
        | nil => rw [hc] at hh; simp at hh
        | cons x t => rw [hc] at hh; simp at hh; simp [BSeries.get, hc, hh]
      have h0 := hb 0 hlen
      rw [hg] at h0
      exact (FBall.inv?_sound hS h0 hi).1

theorem inv_germ_bound {b ib : ℕ → ℂ} {lb : ℕ} (hlb : 1 ≤ lb)
    (hinv : ∀ k, BSeries.seqMul b ib k = if k = 0 then 1 else 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {ν : ℤ} {f r : ℂ} {m : ℝ} (hm : 0 < m)
    (hf : f = (ρ : ℂ) ^ ν * (∑ i ∈ range lb, b i * (ρ : ℂ) ^ ((i : ℤ) - ((0 : ℕ) : ℤ))) + r)
    (hfm : m * ρ ^ ν ≤ ‖f‖) {cB cI : ℝ} (hcB : ∑ i ∈ range lb, ‖b i‖ ≤ cB) (hcI : ∑ i ∈ range lb, ‖ib i‖ ≤ cI) :
    ‖f⁻¹ - (ρ : ℂ) ^ (-ν) * ∑ k ∈ range lb, ib k * (ρ : ℂ) ^ ((k : ℤ) - ((0 : ℕ) : ℤ))‖ ≤
      ρ ^ (-ν) / m * (ρ ^ (lb : ℤ) * cB * cI + ‖r‖ * ρ ^ (-ν) * cI) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hpν : 0 < ρ ^ ν := zpow_pos hρ ν
  have hpν' : 0 < ρ ^ (-ν) := zpow_pos hρ (-ν)
  have hfpos : 0 < ‖f‖ := lt_of_lt_of_le (mul_pos hm hpν) hfm
  have hfne : f ≠ 0 := norm_pos_iff.mp hfpos
  set B := ∑ i ∈ range lb, b i * (ρ : ℂ) ^ ((i : ℤ) - ((0 : ℕ) : ℤ)) with hB
  set T := ∑ k ∈ range lb, ib k * (ρ : ℂ) ^ ((k : ℤ) - ((0 : ℕ) : ℤ)) with hT
  have hcancel : (ρ : ℂ) ^ ν * (ρ : ℂ) ^ (-ν) = 1 := by
    rw [← zpow_add₀ hρc]; simp
  have key : f⁻¹ - (ρ : ℂ) ^ (-ν) * T = f⁻¹ * ((1 - B * T) - r * ((ρ : ℂ) ^ (-ν) * T)) := by
    have : f * ((ρ : ℂ) ^ (-ν) * T) = B * T + r * ((ρ : ℂ) ^ (-ν) * T) := by
      rw [hf]; linear_combination (B * T) * hcancel
    field_simp
    linear_combination (-1 : ℂ) * this
  have htrunc : ‖1 - B * T‖ ≤ ρ ^ (lb : ℤ) * cB * cI := by
    have h1 := pair_trunc_norm b ib lb lb 0 0 lb (by simp) hρ hρ1
    rw [min_self] at h1
    have h2 : ∑ k ∈ range lb, (∑ i ∈ range (k + 1), b i * ib (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((0 + 0 : ℕ) : ℤ)) = 1 := by
      have : ∀ k ∈ range lb, (∑ i ∈ range (k + 1), b i * ib (k - i)) * (ρ : ℂ) ^ ((k : ℤ) - ((0 + 0 : ℕ) : ℤ)) =
          if k = 0 then 1 else 0 := by
        intro k _
        have := hinv k
        simp only [BSeries.seqMul] at this
        rw [this]
        split_ifs with hk <;> simp [hk]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range lb) 0 (fun _ => (1 : ℂ))]
      simp [Finset.mem_range]; omega
    rw [h2] at h1
    have hn : ‖B * T - 1‖ ≤ ρ ^ (((lb : ℕ) : ℤ) - ((0 + 0 : ℕ) : ℤ)) * ((∑ i ∈ range lb, ‖b i‖) * (∑ j ∈ range lb, ‖ib j‖)) := h1
    rw [norm_sub_rev]
    refine hn.trans ?_
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero]
    have : 0 ≤ ρ ^ (lb : ℤ) := zpow_nonneg hρ.le _
    calc ρ ^ (lb : ℤ) * ((∑ i ∈ range lb, ‖b i‖) * (∑ j ∈ range lb, ‖ib j‖))
        ≤ ρ ^ (lb : ℤ) * (cB * cI) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul hcB hcI (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hcB)) this
      _ = _ := by ring
  have hTn : ‖T‖ ≤ cI := by
    refine (norm_sum_le _ _).trans (le_trans ?_ hcI)
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_czpow hρ]
    exact mul_le_of_le_one_right (norm_nonneg _) (zpow_le_one₀ hρ hρ1 (by push_cast; omega))
  have hfinv : ‖f⁻¹‖ ≤ ρ ^ (-ν) / m := by
    rw [norm_inv]
    have : (m * ρ ^ ν)⁻¹ = ρ ^ (-ν) / m := by rw [zpow_neg]; field_simp
    rw [← this]
    exact inv_anti₀ (mul_pos hm hpν) hfm
  rw [key, norm_mul]
  have h3 : ‖(1 - B * T) - r * ((ρ : ℂ) ^ (-ν) * T)‖ ≤ ρ ^ (lb : ℤ) * cB * cI + ‖r‖ * ρ ^ (-ν) * cI := by
    refine (norm_sub_le _ _).trans (add_le_add htrunc ?_)
    rw [norm_mul, norm_mul, norm_czpow hρ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTn hpν'.le) (norm_nonneg _)
  exact mul_le_mul hfinv h3 (norm_nonneg _) (by positivity)

theorem inv?_len {S : ℕ} {Bt I : BSeries} (h : BSeries.inv? S Bt = some I) : I.len = Bt.len := by
  unfold BSeries.inv? at h
  cases hh : Bt.coeffs.head? with
  | none => rw [hh] at h; simp at h
  | some a0 =>
    rw [hh] at h
    dsimp only at h
    cases hi : FBall.inv? S a0 with
    | none => rw [hi] at h; simp at h
    | some i0 =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simpa [BSeries.len] using BSeries.length_invAux S Bt i0 Bt.len

theorem inv?_pos_len {S : ℕ} {Bt I : BSeries} (h : BSeries.inv? S Bt = some I) : 1 ≤ Bt.len := by
  by_contra hc
  have : Bt.coeffs = [] := by simpa [BSeries.len] using hc
  simp [BSeries.inv?, this] at h

theorem bseries_norm_le {S : ℕ} (hS : 0 < S) {X : BSeries} {x : ℕ → ℂ} (h : X.Contains S x) :
    ∑ i ∈ range X.len, ‖x i‖ ≤ (((⟨0, [X], 0, 0⟩ : LogLaurent).coefNorm S : ℚ) : ℝ) := by
  unfold coefNorm
  simp only [List.length_singleton, Finset.range_one, Finset.sum_singleton]
  have e : ((⟨0, [X], 0, 0⟩ : LogLaurent).ser 0) = X := by simp [ser]
  rw [e, Rat.cast_sum]
  exact Finset.sum_le_sum fun i hi => FBall.norm_le_normUp hS (h i (Finset.mem_range.mp hi))

/-! ### Uniqueness of expansions in `(ρ, log ρ)` -/

theorem tendsto_cpow_log (i j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ j * (Real.log ρ : ℂ) ^ i) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_log_pow_mul_pow i j hj)
  rw [Complex.ofReal_zero] at h
  refine h.congr fun ρ => ?_
  simp only [Function.comp]; push_cast; ring

theorem tendsto_cpow_poly (q : Polynomial ℂ) (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ j * q.eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_finsetSum (range (q.natDegree + 1)) fun i _ =>
    (tendsto_cpow_log i j hj).const_mul (q.coeff i)
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr fun ρ => ?_
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem poly_log_tendsto {p : Polynomial ℂ} {ℓ : ℂ}
    (h : Tendsto (fun ρ : ℝ => p.eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 ℓ)) : p = Polynomial.C ℓ := by
  by_contra hne
  have h0 : Tendsto (fun ρ : ℝ => (p - Polynomial.C ℓ).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := h.sub_const ℓ
    simpa using this
  by_cases hd : 0 < (p - Polynomial.C ℓ).degree
  · have hz : Tendsto (fun ρ : ℝ => ‖(Real.log ρ : ℂ)‖) (𝓝[>] 0) atTop := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h1 := Polynomial.tendsto_norm_atTop (p - Polynomial.C ℓ) hd hz
    exact not_tendsto_atTop_of_tendsto_nhds h0.norm h1
  · obtain ⟨c, hc⟩ : ∃ c, p - Polynomial.C ℓ = Polynomial.C c :=
      ⟨_, Polynomial.eq_C_of_degree_le_zero (not_lt.mp hd)⟩
    rw [hc] at h0
    simp only [Polynomial.eval_C] at h0
    have : c = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    rw [this, Polynomial.C_0] at hc
    exact hne (sub_eq_zero.mp hc)

theorem expansion_unique : ∀ (n N : ℕ) (p : ℕ → Polynomial ℂ) (ℓ : ℂ),
    Tendsto (fun ρ : ℝ => ∑ j ∈ range n, (ρ : ℂ) ^ ((j : ℤ) - (N : ℤ)) * (p j).eval (Real.log ρ : ℂ))
      (𝓝[>] 0) (𝓝 ℓ) → (∀ j < n, j < N → p j = 0) ∧ (N < n → p N = Polynomial.C ℓ) := by
  intro n
  induction n with
  | zero => intro N p ℓ _; exact ⟨fun j hj => absurd hj (by omega), fun h => absurd h (by omega)⟩
  | succ n ih =>
    intro N p ℓ h
    have hsplit : ∀ ρ : ℝ, ∑ j ∈ range (n + 1), (ρ : ℂ) ^ ((j : ℤ) - (N : ℤ)) * (p j).eval (Real.log ρ : ℂ) =
        (∑ j ∈ range n, (ρ : ℂ) ^ (((j + 1 : ℕ) : ℤ) - (N : ℤ)) * (p (j + 1)).eval (Real.log ρ : ℂ)) +
          (ρ : ℂ) ^ (((0 : ℕ) : ℤ) - (N : ℤ)) * (p 0).eval (Real.log ρ : ℂ) := fun ρ =>
      Finset.sum_range_succ' _ _
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · -- N = 0
      have hrest : Tendsto (fun ρ : ℝ => ∑ j ∈ range n, (ρ : ℂ) ^ (((j + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) *
          (p (j + 1)).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := tendsto_finsetSum (range n) fun j _ => tendsto_cpow_poly (p (j + 1)) (j + 1) (by omega)
        simp only [Finset.sum_const_zero] at this
        refine this.congr fun ρ => ?_
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_zero, sub_zero, zpow_natCast]
      have h0 : Tendsto (fun ρ : ℝ => (p 0).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 ℓ) := by
        have := h.sub hrest
        rw [sub_zero] at this
        refine this.congr fun ρ => ?_
        rw [hsplit]; simp
      exact ⟨fun j hj hjN => absurd hjN (by omega), fun _ => poly_log_tendsto h0⟩
    · -- N ≥ 1 : the lowest term must vanish
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hNtend : Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ (N' + 1)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ρ : ℝ => (ρ : ℂ) ^ (N' + 1)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hρN : Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ (N' + 1) * ∑ j ∈ range (n + 1),
          (ρ : ℂ) ^ ((j : ℤ) - ((N' + 1 : ℕ) : ℤ)) * (p j).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hNtend.mul h
      have hrest : Tendsto (fun ρ : ℝ => ∑ j ∈ range n, (ρ : ℂ) ^ (j + 1) * (p (j + 1)).eval (Real.log ρ : ℂ))
          (𝓝[>] 0) (𝓝 0) := by
        have := tendsto_finsetSum (range n) fun j _ => tendsto_cpow_poly (p (j + 1)) (j + 1) (by omega)
        simpa using this
      have h0 : Tendsto (fun ρ : ℝ => (p 0).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := hρN.sub hrest
        rw [sub_zero] at this
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show (ρ : ℝ) ≠ 0 from hρ.out.ne')
        rw [hsplit, mul_add, Finset.mul_sum]
        have e1 : ∀ j : ℕ, (ρ : ℂ) ^ (N' + 1) * ((ρ : ℂ) ^ (((j + 1 : ℕ) : ℤ) - ((N' + 1 : ℕ) : ℤ)) *
            (p (j + 1)).eval (Real.log ρ : ℂ)) = (ρ : ℂ) ^ (j + 1) * (p (j + 1)).eval (Real.log ρ : ℂ) := by
          intro j
          have e3 : ((N' + 1 : ℕ) : ℤ) + (((j + 1 : ℕ) : ℤ) - ((N' + 1 : ℕ) : ℤ)) = ((j + 1 : ℕ) : ℤ) := by ring
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hρc, e3, zpow_natCast]
        have e2 : (ρ : ℂ) ^ (N' + 1) * ((ρ : ℂ) ^ (((0 : ℕ) : ℤ) - ((N' + 1 : ℕ) : ℤ)) *
            (p 0).eval (Real.log ρ : ℂ)) = (p 0).eval (Real.log ρ : ℂ) := by
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hρc]; simp
        rw [Finset.sum_congr rfl fun j _ => e1 j, e2]; ring
      have hp0 : p 0 = 0 := by
        have := poly_log_tendsto h0
        simpa using this
      have hrec : Tendsto (fun ρ : ℝ => ∑ j ∈ range n, (ρ : ℂ) ^ ((j : ℤ) - (N' : ℤ)) *
          (p (j + 1)).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 ℓ) := by
        refine h.congr fun ρ => ?_
        rw [hsplit, hp0]
        simp only [Polynomial.eval_zero, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun j _ => by congr 2; push_cast; ring
      obtain ⟨h1, h2⟩ := ih N' (fun j => p (j + 1)) ℓ hrec
      refine ⟨fun j hj hjN => ?_, fun hlt => h2 (by omega)⟩
      rcases j with _ | j
      · exact hp0
      · exact h1 j (by omega) (by omega)

theorem evR_C (u z : ℂ) (p : Polynomial ℂ) : evR u z (Polynomial.C p) = p.eval u := by simp [evR]

/-- the polynomial attached to a list of coefficient polynomials -/
noncomputable def listPoly (Q : List (Polynomial ℂ)) : Polynomial (Polynomial ℂ) :=
  ∑ l ∈ range Q.length, Polynomial.C (Q.getD l 0) * Polynomial.X ^ l

theorem coeff_listPoly (Q : List (Polynomial ℂ)) (l : ℕ) : (listPoly Q).coeff l = Q.getD l 0 := by
  unfold listPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hl : l < Q.length
  · simp [hl]
  · simp [hl, List.getD_eq_default _ _ (not_lt.mp hl)]

theorem evR_listPoly (Q : List (Polynomial ℂ)) (u z : ℂ) :
    evR u z (listPoly Q) = ∑ l ∈ range Q.length, (Q.getD l 0).eval u * z ^ l := by
  simp only [listPoly, map_sum, map_mul, map_pow, evR_C, evR_X]

theorem evR_expand (D : Polynomial (Polynomial ℂ)) {N : ℕ} (hN : ∀ l, (D.coeff l).natDegree ≤ N) (u z : ℂ) :
    evR u z D = ∑ k ∈ range (N + 1), u ^ k *
      ∑ l ∈ range (D.natDegree + 1), (D.coeff l).coeff k * z ^ l := by
  have h1 : evR u z D = ∑ l ∈ range (D.natDegree + 1), (D.coeff l).eval u * z ^ l := by
    simp only [evR, Polynomial.coe_eval₂RingHom]
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun l _ => by simp
  have h2 : ∀ l, (D.coeff l).eval u = ∑ k ∈ range (N + 1), (D.coeff l).coeff k * u ^ k := fun l =>
    Polynomial.eval_eq_sum_range' (by have := hN l; omega) u
  rw [h1]
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem poly_expansion_unique {e : ℕ} (he : 0 < e) (D : Polynomial (Polynomial ℂ)) {ℓ : ℂ}
    (h : Tendsto (fun ε : ℝ => evR (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) (Complex.log (ε : ℂ)) D) (𝓝[>] 0) (𝓝 ℓ)) :
    (∀ l k, (l, k) ≠ (0, 0) → (D.coeff l).coeff k = 0) ∧ (D.coeff 0).coeff 0 = ℓ := by
  have hen : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (D.coeff l).natDegree ≤ N := by
    refine ⟨D.support.sup fun l => (D.coeff l).natDegree, fun l => ?_⟩
    by_cases hl : l ∈ D.support
    · exact Finset.le_sup (f := fun l => (D.coeff l).natDegree) hl
    · rw [Polynomial.notMem_support_iff.mp hl]; simp
  -- pass to the radius ρ = ε^(1/e)
  have hpow : Tendsto (fun ρ : ℝ => ρ ^ e) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (continuous_pow e).tendsto (0 : ℝ)
      rw [zero_pow he.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact pow_pos hρ e
  have hG := h.comp hpow
  have hG' : Tendsto (fun ρ : ℝ => evR ((ρ : ℂ)⁻¹) ((e : ℂ) * (Real.log ρ : ℂ)) D) (𝓝[>] 0) (𝓝 ℓ) := by
    refine hG.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : (0 : ℝ) < ρ := hρ
    simp only [Function.comp]
    have e1 : (ρ ^ e) ^ ((e : ℝ)⁻¹) = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, mul_inv_cancel₀ hen, Real.rpow_one]
    have e2 : Complex.log ((ρ ^ e : ℝ) : ℂ) = (e : ℂ) * (Real.log ρ : ℂ) := by
      rw [← Complex.ofReal_log (pow_pos hρ0 e).le, Real.log_pow]; push_cast; ring
    rw [e1, e2]; push_cast; rfl
  -- expansion in powers of ρ
  set Lg : ℕ := D.natDegree + 1 with hLg
  let P : ℕ → Polynomial ℂ := fun k => ∑ l ∈ range Lg, Polynomial.C ((D.coeff l).coeff k * (e : ℂ) ^ l) * Polynomial.X ^ l
  have hexp : ∀ ρ : ℝ, 0 < ρ → evR ((ρ : ℂ)⁻¹) ((e : ℂ) * (Real.log ρ : ℂ)) D =
      ∑ j ∈ range (N + 1), (ρ : ℂ) ^ ((j : ℤ) - (N : ℤ)) * (P (N - j)).eval (Real.log ρ : ℂ) := by
    intro ρ hρ
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [evR_expand D hN]
    rw [← Finset.sum_range_reflect _ (N + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN := Finset.mem_range.mp hj
    have e1 : N + 1 - 1 - j = N - j := by omega
    rw [e1]
    have e2 : ((ρ : ℂ)⁻¹) ^ (N - j) = (ρ : ℂ) ^ ((j : ℤ) - (N : ℤ)) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1; push_cast [Nat.cast_sub (by omega : j ≤ N)]; ring
    rw [e2]
    congr 1
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hG2 : Tendsto (fun ρ : ℝ => ∑ j ∈ range (N + 1), (ρ : ℂ) ^ ((j : ℤ) - (N : ℤ)) *
      (P (N - j)).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 ℓ) := by
    refine hG'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact hexp ρ hρ
  obtain ⟨h1, h2⟩ := expansion_unique (N + 1) N (fun j => P (N - j)) ℓ hG2
  -- coefficients of P
  have hcP : ∀ k l, (P k).coeff l = if l < Lg then (D.coeff l).coeff k * (e : ℂ) ^ l else 0 := by
    intro k l
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hl : l < Lg
    · simp [hl]
    · simp [hl]
  have hD0 : ∀ l, Lg ≤ l → D.coeff l = 0 := fun l hl => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hkey : ∀ k l, 1 ≤ k → (D.coeff l).coeff k = 0 := by
    intro k l hk
    by_cases hkN : k ≤ N
    · have hP0 : P k = 0 := by
        have := h1 (N - k) (by omega) (by omega)
        simpa [show N - (N - k) = k by omega] using this
      by_cases hl : l < Lg
      · have := congrArg (fun q => q.coeff l) hP0
        simp only [hcP, if_pos hl, Polynomial.coeff_zero] at this
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ heC)
      · rw [hD0 l (by omega)]; simp
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)
  have hP0 : P 0 = Polynomial.C ℓ := by simpa using h2 (by omega)
  have hk0 : ∀ l, (D.coeff l).coeff 0 = if l = 0 then ℓ else 0 := by
    intro l
    by_cases hl : l < Lg
    · have := congrArg (fun q => q.coeff l) hP0
      simp only [hcP, if_pos hl, Polynomial.coeff_C] at this
      by_cases hl0 : l = 0
      · subst hl0; simpa using this
      · simp only [hl0, if_false] at this ⊢
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ heC)
    · rw [hD0 l (by omega)]; simp; omega
  refine ⟨fun l k hlk => ?_, by simpa using hk0 0⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : l ≠ 0 := fun h => hlk (by simp [h])
    rw [hk0 l, if_neg this]
  · exact hkey k l hk


end LogLaurent

open LogLaurent

/-! ## 3. Closure -/

/-- constants and polynomials in `ρ` (e.g. `z = a + κ' ρ^e`) -/
theorem represents_const {S : ℕ} (hS : 0 < S) {c : FBall} {v : ℂ} (hv : c.Contains S v) (ord : ℤ) :
    (LogLaurent.const c ord).Represents S (fun _ => v) := by
  refine ⟨fun l i => if i = 0 then v else 0, ?_, by simp [LogLaurent.const], continuousOn_const, ?_⟩
  · intro l j hj
    have hl : l = 0 := by
      by_contra h
      have h1 : (LogLaurent.const c ord).coeffs.length ≤ l := by simp [LogLaurent.const]; omega
      rw [len_ser_of_ge h1] at hj; omega
    subst hl
    have hj0 : j = 0 := by simpa [LogLaurent.const, LogLaurent.ser, BSeries.len] using hj
    subst hj0
    simpa [LogLaurent.const, LogLaurent.ser, BSeries.get] using hv
  · intro ρ _; simp [LogLaurent.evalAt, LogLaurent.const, LogLaurent.ser, BSeries.len]

theorem represents_poly {S : ℕ} (hS : 0 < S) {B : BSeries} {b : ℕ → ℂ} (hb : B.Contains S b) (ord : ℤ) :
    (LogLaurent.poly B ord).Represents S (fun ρ => ∑ i ∈ range B.len, b i * (ρ : ℂ) ^ i) := by
  refine ⟨fun l i => b i, ?_, by simp [LogLaurent.poly], ?_, ?_⟩
  · intro l j hj
    have hl : l = 0 := by
      by_contra h
      have h1 : (LogLaurent.poly B ord).coeffs.length ≤ l := by simp [LogLaurent.poly]; omega
      rw [len_ser_of_ge h1] at hj; omega
    subst hl
    have hj' : j < B.len := by simpa [LogLaurent.poly, LogLaurent.ser] using hj
    simpa [LogLaurent.poly, LogLaurent.ser] using hb j hj'
  · exact Continuous.continuousOn (by fun_prop)
  · intro ρ _; simp [LogLaurent.evalAt, LogLaurent.poly, LogLaurent.ser]

theorem represents_add {S : ℕ} (hS : 0 < S) {A B : LogLaurent} {f g : ℝ → ℂ}
    (hf : A.Represents S f) (hg : B.Represents S g) : (A.add B).Represents S (fun ρ => f ρ + g ρ) := by
  obtain ⟨a, ha, hA0, hAc, hAb⟩ := hf
  obtain ⟨b, hb, hB0, hBc, hBb⟩ := hg
  have ha' := encAll_ea ha
  have hb' := encAll_ea hb
  refine ⟨_, (add_encAll ha' hb').enc, ?_, hAc.add hBc, ?_⟩
  · show 0 ≤ A.rem + B.rem
    exact add_nonneg hA0 hB0
  · intro ρ hρ
    rw [evalAt_add ha' hb' ρ, evalAt_ea, evalAt_ea]
    have h1 := hAb ρ hρ
    have h2 := hBb ρ hρ
    have hm1 : ρ ^ A.ord ≤ ρ ^ (min A.ord B.ord) := zpow_mono_le hρ.1 hρ.2 (min_le_left _ _)
    have hm2 : ρ ^ B.ord ≤ ρ ^ (min A.ord B.ord) := zpow_mono_le hρ.1 hρ.2 (min_le_right _ _)
    have hA0' : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hA0
    have hB0' : (0 : ℝ) ≤ (B.rem : ℝ) := by exact_mod_cast hB0
    calc ‖f ρ + g ρ - (A.evalAt a ρ + B.evalAt b ρ)‖
        = ‖(f ρ - A.evalAt a ρ) + (g ρ - B.evalAt b ρ)‖ := by ring_nf
      _ ≤ ‖f ρ - A.evalAt a ρ‖ + ‖g ρ - B.evalAt b ρ‖ := norm_add_le _ _
      _ ≤ (A.rem : ℝ) * ρ ^ (min A.ord B.ord) + (B.rem : ℝ) * ρ ^ (min A.ord B.ord) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left hm1 hA0')) (h2.trans (mul_le_mul_of_nonneg_left hm2 hB0'))
      _ = (((A.add B).rem : ℚ) : ℝ) * ρ ^ (A.add B).ord := by
          show _ = (((A.rem + B.rem : ℚ)) : ℝ) * ρ ^ (min A.ord B.ord)
          push_cast; ring

theorem represents_neg {S : ℕ} {A : LogLaurent} {f : ℝ → ℂ} (hf : A.Represents S f) :
    A.neg.Represents S (fun ρ => -f ρ) := by
  obtain ⟨a, ha, hA0, hAc, hAb⟩ := hf
  have hs : ∀ l, A.neg.ser l = BSeries.neg (A.ser l) := fun l => getD_map_ser A BSeries.neg rfl l
  refine ⟨fun l i => -a l i, ?_, hA0, hAc.neg, ?_⟩
  · intro l
    rw [hs l]
    exact BSeries.neg_sound (ha l)
  · intro ρ hρ
    rw [evalAt_neg]
    have := hAb ρ hρ
    calc ‖-f ρ - -A.evalAt a ρ‖ = ‖f ρ - A.evalAt a ρ‖ := by rw [← norm_neg]; ring_nf
      _ ≤ _ := this

theorem represents_sub {S : ℕ} (hS : 0 < S) {A B : LogLaurent} {f g : ℝ → ℂ}
    (hf : A.Represents S f) (hg : B.Represents S g) : (A.sub B).Represents S (fun ρ => f ρ - g ρ) := by
  have := represents_add hS hf (represents_neg hg)
  simpa [LogLaurent.sub, sub_eq_add_neg] using this

theorem represents_smul {S : ℕ} (hS : 0 < S) {c : FBall} {v : ℂ} (hv : c.Contains S v) {A : LogLaurent}
    {f : ℝ → ℂ} (hf : A.Represents S f) : (A.smul S c).Represents S (fun ρ => v * f ρ) := by
  obtain ⟨a, ha, hA0, hAc, hAb⟩ := hf
  have hs : ∀ l, (A.smul S c).ser l = BSeries.scale S c (A.ser l) := fun l =>
    getD_map_ser A (BSeries.scale S c) (by simp [BSeries.scale]) l
  have hn : (0 : ℚ) ≤ FBall.normUp S c := by unfold FBall.normUp; positivity
  refine ⟨fun l i => v * a l i, ?_, ?_, continuousOn_const.mul hAc, ?_⟩
  · intro l
    rw [hs l]
    exact BSeries.scale_sound hS hv (ha l)
  · show 0 ≤ A.rem * FBall.normUp S c
    exact mul_nonneg hA0 hn
  · intro ρ hρ
    rw [evalAt_smul]
    have h1 := hAb ρ hρ
    have hv' := FBall.norm_le_normUp hS hv
    have hpos : 0 ≤ (A.rem : ℝ) * ρ ^ A.ord := by
      have : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hA0
      exact mul_nonneg this (zpow_nonneg hρ.1.le _)
    calc ‖v * f ρ - v * A.evalAt a ρ‖ = ‖v‖ * ‖f ρ - A.evalAt a ρ‖ := by rw [← mul_sub, norm_mul]
      _ ≤ ((FBall.normUp S c : ℚ) : ℝ) * ((A.rem : ℝ) * ρ ^ A.ord) :=
          mul_le_mul hv' h1 (norm_nonneg _) (by exact_mod_cast hn)
      _ = (((A.smul S c).rem : ℚ) : ℝ) * ρ ^ (A.smul S c).ord := by
          show _ = (((A.rem * FBall.normUp S c : ℚ)) : ℝ) * ρ ^ A.ord
          push_cast; ring

theorem represents_mul {S : ℕ} (hS : 0 < S) {A B : LogLaurent} {f g : ℝ → ℂ}
    (hf : A.Represents S f) (hg : B.Represents S g) : (A.mul S B).Represents S (fun ρ => f ρ * g ρ) :=
  LogLaurent.represents_mul' hS hf hg

theorem represents_pow {S : ℕ} (hS : 0 < S) {A : LogLaurent} {f : ℝ → ℂ} (hf : A.Represents S f) (k : ℕ) :
    (A.pow S k).Represents S (fun ρ => f ρ ^ k) := by
  induction k with
  | zero =>
    have := represents_const hS (FBall.one_sound hS) A.ord
    simpa [LogLaurent.pow, LogLaurent.one] using this
  | succ k ih =>
    have := represents_mul hS ih hf
    simpa [LogLaurent.pow, pow_succ] using this

/-- primitive, including `ρ^{-1} ↦ log ρ`: the germ of a primitive with certified end constant. -/
theorem represents_primitive {S : ℕ} (hS : 0 < S) {A : LogLaurent} {g G : ℝ → ℂ} {c0 : FBall}
    (h : A.PrimitiveOf S g G c0) (hord : 0 ≤ A.ord) : (A.primitive c0).Represents S G := by
  obtain ⟨hGc, hGd, a, hA, c, hc0, hlim⟩ := h
  obtain ⟨hAe, hA0, hAc, hAb⟩ := hA
  have hPE := LogLaurent.primitiveFormal_encAll hS hAe
  have hP : 0 < A.primitiveFormal.coeffs.length := by rw [LogLaurent.primitive_len]; omega
  refine ⟨_, (LogLaurent.addConst_encAll hPE hP hc0).enc, ?_, hGc, ?_⟩
  · show 0 ≤ A.rem / ((A.ord + 1 : ℤ) : ℚ)
    exact div_nonneg hA0 (by exact_mod_cast (by omega : (0 : ℤ) ≤ A.ord + 1))
  · intro ρ hρ
    have hfp := LogLaurent.primitive_remainder_bound hord hA0 hAc hAb hGc hGd hlim ρ hρ
    have hev := LogLaurent.evalAt_addConst hPE hP hc0 ρ
    show ‖G ρ - (A.primitiveFormal.addConst c0).evalAt _ ρ‖ ≤ (((A.rem / ((A.ord + 1 : ℤ) : ℚ) : ℚ)) : ℝ) * ρ ^ (A.ord + 1)
    rw [hev]
    refine hfp.trans (le_of_eq ?_)
    push_cast
    ring

/-- reciprocal of a unit germ with a lower bound on the segment. -/
theorem represents_inv {S : ℕ} (hS : 0 < S) {A AI : LogLaurent} {f : ℝ → ℂ} (hf : A.Represents S f)
    {m : ℚ} {i0 : ℕ} (hinv : A.inv? S m i0 = some AI)
    (hm : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (m : ℝ) * ρ ^ ((i0 : ℤ) - (A.q : ℤ)) ≤ ‖f ρ‖) :
    AI.Represents S (fun ρ => (f ρ)⁻¹) := by
  obtain ⟨a, ha, hA0, hAc, hAb⟩ := hf
  unfold LogLaurent.inv? at hinv
  split_ifs at hinv with hc
  obtain ⟨hlen1, hm0, hzero⟩ := hc
  obtain ⟨Ib, hIb, hAI⟩ := Option.map_eq_some_iff.mp hinv
  subst hAI
  have hE := LogLaurent.encAll_ea ha
  set Bt : BSeries := ⟨(A.ser 0).coeffs.drop i0⟩ with hBt
  set ν : ℤ := (i0 : ℤ) - (A.q : ℤ) with hν
  have hlb : 1 ≤ Bt.len := LogLaurent.inv?_pos_len hIb
  have hBtlen : Bt.len = (A.ser 0).len - i0 := by simp [hBt, BSeries.len]
  have hi0 : i0 + Bt.len = (A.ser 0).len := by omega
  set b : ℕ → ℂ := fun j => A.ea a 0 (i0 + j) with hb
  have hBtC : Bt.Contains S b := by
    intro j hj
    have : Bt.get j = (A.ser 0).get (i0 + j) := by
      simp [hBt, BSeries.get, List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm]
    rw [this]
    exact hE 0 (i0 + j)
  have hb0 := LogLaurent.inv?_ne_zero hS hBtC hIb
  obtain ⟨ib, hib⟩ := LogLaurent.exists_invSeq b hb0
  have hIbC := (BSeries.inv?_sound hS hBtC hib hIb).2
  have hIblen := LogLaurent.inv?_len hIb
  have hz : ∀ i, i < i0 → A.ea a 0 i = 0 := by
    intro i hi
    have := List.all_eq_true.mp hzero i (List.mem_range.mpr hi)
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true this
    exact LogLaurent.zeroBall_contains ⟨h1, h2, h3⟩ (hE 0 i)
  have hEform : ∀ ρ : ℝ, 0 < ρ → A.evalAt a ρ = (ρ : ℂ) ^ ν *
      ∑ i ∈ range Bt.len, b i * (ρ : ℂ) ^ ((i : ℤ) - ((0 : ℕ) : ℤ)) := by
    intro ρ hρ
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [← LogLaurent.evalAt_ea]
    unfold LogLaurent.evalAt
    rw [hlen1]
    simp only [Finset.sum_range_one, pow_zero, one_mul]
    rw [← hi0, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => by rw [hz i (Finset.mem_range.mp hi)]; simp),
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hb, Nat.cast_zero, sub_zero]
    have : ((i0 + j : ℕ) : ℤ) - (A.q : ℤ) = ν + (j : ℤ) := by simp [hν]; ring
    rw [this, zpow_add₀ hρc]; ring
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hfne : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, f ρ ≠ 0 := fun ρ hρ => by
    have := lt_of_lt_of_le (mul_pos hmR (zpow_pos hρ.1 ν)) (hm ρ hρ)
    exact norm_pos_iff.mp this
  set s : ℕ := (-ν).toNat with hs
  show LogLaurent.Represents S ⟨ν.toNat, [BSeries.shift s Ib], min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν),
    (⟨0, [Ib], 0, 0⟩ : LogLaurent).coefNorm S / m * ((⟨0, [Bt], 0, 0⟩ : LogLaurent).coefNorm S + A.rem)⟩
    (fun ρ => (f ρ)⁻¹)
  refine ⟨fun l i => if l = 0 then (if s ≤ i then ib (i - s) else 0) else 0, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = 0
    · subst hl
      have := BSeries.shift_sound hIbC s
      simpa [LogLaurent.ser] using this
    · intro j hj
      exfalso
      have : (LogLaurent.ser (⟨ν.toNat, [BSeries.shift s Ib], min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν),
          (⟨0, [Ib], 0, 0⟩ : LogLaurent).coefNorm S / m * ((⟨0, [Bt], 0, 0⟩ : LogLaurent).coefNorm S + A.rem)⟩ :
          LogLaurent) l).len = 0 := LogLaurent.len_ser_of_ge (by simp; omega)
      omega
  · show 0 ≤ (⟨0, [Ib], 0, 0⟩ : LogLaurent).coefNorm S / m * ((⟨0, [Bt], 0, 0⟩ : LogLaurent).coefNorm S + A.rem)
    exact mul_nonneg (div_nonneg (LogLaurent.coefNormQ_nonneg S _) hm0.le)
      (add_nonneg (LogLaurent.coefNormQ_nonneg S _) hA0)
  · exact hAc.inv₀ hfne
  · intro ρ hρ
    obtain ⟨hρ0, hρ1⟩ := hρ
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    have hEv : (⟨ν.toNat, [BSeries.shift s Ib], min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν),
        (⟨0, [Ib], 0, 0⟩ : LogLaurent).coefNorm S / m * ((⟨0, [Bt], 0, 0⟩ : LogLaurent).coefNorm S + A.rem)⟩ :
        LogLaurent).evalAt (fun l i => if l = 0 then (if s ≤ i then ib (i - s) else 0) else 0) ρ =
        (ρ : ℂ) ^ (-ν) * ∑ k ∈ range Bt.len, ib k * (ρ : ℂ) ^ ((k : ℤ) - ((0 : ℕ) : ℤ)) := by
      unfold LogLaurent.evalAt
      simp only [List.length_singleton, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      have hl : ((BSeries.shift s Ib)).len = s + Bt.len := by rw [BSeries.len_shift, hIblen]
      show ∑ i ∈ range (BSeries.shift s Ib).len, (if s ≤ i then ib (i - s) else 0) *
          (ρ : ℂ) ^ ((i : ℤ) - ((ν.toNat : ℕ) : ℤ)) = _
      rw [hl, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => by
        have := Finset.mem_range.mp hi
        simp [not_le.mpr this]), zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : ((s + j : ℕ) : ℤ) - ((ν.toNat : ℕ) : ℤ) = -ν + (j : ℤ) := by omega
      simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left, Nat.cast_zero, sub_zero]
      rw [e1, zpow_add₀ hρc]; ring
    rw [hEv]
    have hrep : ∀ ρ' : ℝ, 0 < ρ' → True := fun _ _ => trivial
    -- decomposition of f
    have hfform : f ρ = (ρ : ℂ) ^ ν * (∑ i ∈ range Bt.len, b i * (ρ : ℂ) ^ ((i : ℤ) - ((0 : ℕ) : ℤ))) +
        (f ρ - A.evalAt a ρ) := by rw [← hEform ρ hρ0]; ring
    have hcB := LogLaurent.bseries_norm_le hS hBtC
    have hcI := LogLaurent.bseries_norm_le hS hIbC
    rw [hIblen] at hcI
    have hb1 := LogLaurent.inv_germ_bound (b := b) (ib := ib) hlb hib hρ0 hρ1 hmR hfform (hm ρ ⟨hρ0, hρ1⟩) hcB hcI
    have hr := hAb ρ ⟨hρ0, hρ1⟩
    have hrem0 : (0 : ℝ) ≤ (A.rem : ℝ) := by exact_mod_cast hA0
    have hcB0 := LogLaurent.coefNorm_nonneg S (⟨0, [Bt], 0, 0⟩ : LogLaurent)
    have hcI0 := LogLaurent.coefNorm_nonneg S (⟨0, [Ib], 0, 0⟩ : LogLaurent)
    set cB : ℝ := (((⟨0, [Bt], 0, 0⟩ : LogLaurent).coefNorm S : ℚ) : ℝ) with hcBdef
    set cI : ℝ := (((⟨0, [Ib], 0, 0⟩ : LogLaurent).coefNorm S : ℚ) : ℝ) with hcIdef
    have hpν : 0 < ρ ^ (-ν) := zpow_pos hρ0 _
    have e1 : ρ ^ (-ν) / (m : ℝ) * (ρ ^ (Bt.len : ℤ) * cB * cI + ‖f ρ - A.evalAt a ρ‖ * ρ ^ (-ν) * cI) ≤
        ρ ^ (-ν) / (m : ℝ) * (ρ ^ (Bt.len : ℤ) * cB * cI + ((A.rem : ℝ) * ρ ^ A.ord) * ρ ^ (-ν) * cI) := by
      have : 0 ≤ ρ ^ (-ν) / (m : ℝ) := by positivity
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) this
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hpν.le) hcI0
    have h1 : ρ ^ (-ν) * ρ ^ (Bt.len : ℤ) = ρ ^ ((Bt.len : ℤ) - ν) := by
      rw [← zpow_add₀ hρ0.ne']; congr 1; ring
    have h2 : ρ ^ (-ν) * (ρ ^ A.ord * ρ ^ (-ν)) = ρ ^ (A.ord - 2 * ν) := by
      rw [← zpow_add₀ hρ0.ne', ← zpow_add₀ hρ0.ne']; congr 1; ring
    have e2 : ρ ^ (-ν) / (m : ℝ) * (ρ ^ (Bt.len : ℤ) * cB * cI + ((A.rem : ℝ) * ρ ^ A.ord) * ρ ^ (-ν) * cI) =
        cI / (m : ℝ) * (cB * (ρ ^ (-ν) * ρ ^ (Bt.len : ℤ)) + (A.rem : ℝ) * (ρ ^ (-ν) * (ρ ^ A.ord * ρ ^ (-ν)))) := by
      ring
    have hX : ρ ^ ((Bt.len : ℤ) - ν) ≤ ρ ^ (min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν)) :=
      zpow_mono_le hρ0 hρ1 (min_le_left _ _)
    have hY : ρ ^ (A.ord - 2 * ν) ≤ ρ ^ (min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν)) :=
      zpow_mono_le hρ0 hρ1 (min_le_right _ _)
    refine hb1.trans (e1.trans (le_of_eq_of_le e2 ?_))
    rw [h1, h2]
    have hcm : 0 ≤ cI / (m : ℝ) := by positivity
    calc cI / (m : ℝ) * (cB * ρ ^ ((Bt.len : ℤ) - ν) + (A.rem : ℝ) * ρ ^ (A.ord - 2 * ν))
        ≤ cI / (m : ℝ) * (cB * ρ ^ (min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν)) +
            (A.rem : ℝ) * ρ ^ (min ((Bt.len : ℤ) - ν) (A.ord - 2 * ν))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hX hcB0)
            (mul_le_mul_of_nonneg_left hY hrem0)) hcm
      _ = _ := by push_cast; ring



/-- the facts of a successful `inv?` used by `represents_log`. -/
theorem inv?_facts {S : ℕ} {A AI : LogLaurent} {a : ℕ → ℕ → ℂ} (ha : A.Enc S a) {m : ℚ} {i0 : ℕ}
    (hinv : A.inv? S m i0 = some AI) :
    A.coeffs.length = 1 ∧ i0 < (A.ser 0).len ∧ ∀ i, i < i0 → A.ea a 0 i = 0 := by
  have hE := LogLaurent.encAll_ea ha
  unfold LogLaurent.inv? at hinv
  split_ifs at hinv with hc
  obtain ⟨hlen1, hm0, hzero⟩ := hc
  obtain ⟨Ib, hIb, -⟩ := Option.map_eq_some_iff.mp hinv
  have hlb := LogLaurent.inv?_pos_len hIb
  have hBtlen : (⟨(A.ser 0).coeffs.drop i0⟩ : BSeries).len = (A.ser 0).len - i0 := by simp [BSeries.len]
  refine ⟨hlen1, by omega, ?_⟩
  intro i hi
  have := List.all_eq_true.mp hzero i (List.mem_range.mpr hi)
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true this
  exact LogLaurent.zeroBall_contains ⟨h1, h2, h3⟩ (hE 0 i)

/-- a germ with a single log-free series and leading index `i0`: `ρ^ν` times a polynomial. -/
theorem evalAt_lead (A : LogLaurent) (a : ℕ → ℕ → ℂ) {i0 n : ℕ} (hlen1 : A.coeffs.length = 1)
    (hn : (A.ser 0).len = i0 + n) (hz : ∀ i, i < i0 → A.ea a 0 i = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    A.evalAt a ρ = (ρ : ℂ) ^ ((i0 : ℤ) - (A.q : ℤ)) *
      ∑ j ∈ range n, A.ea a 0 (i0 + j) * (ρ : ℂ) ^ j := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [← LogLaurent.evalAt_ea]
  unfold LogLaurent.evalAt
  rw [hlen1]
  simp only [Finset.sum_range_one, pow_zero, one_mul]
  rw [hn, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => by rw [hz i (Finset.mem_range.mp hi)]; simp),
    zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ((i0 + j : ℕ) : ℤ) - (A.q : ℤ) = ((i0 : ℤ) - (A.q : ℤ)) + (j : ℤ) := by push_cast; ring
  rw [this, zpow_add₀ hρc, zpow_natCast]; ring

theorem lead_ratio_tendsto {A : LogLaurent} {a : ℕ → ℕ → ℂ} {Φ : ℝ → ℂ} {i0 n : ℕ} (hlen1 : A.coeffs.length = 1)
    (hn : (A.ser 0).len = i0 + n) (hn0 : 1 ≤ n) (hz : ∀ i, i < i0 → A.ea a 0 i = 0)
    (hAb : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖Φ ρ - A.evalAt a ρ‖ ≤ (A.rem : ℝ) * ρ ^ A.ord)
    (hlead : (i0 : ℤ) - (A.q : ℤ) < A.ord) :
    Tendsto (fun ρ : ℝ => Φ ρ / (ρ : ℂ) ^ ((i0 : ℤ) - (A.q : ℤ))) (𝓝[>] 0) (𝓝 (A.ea a 0 i0)) := by
  set ν : ℤ := (i0 : ℤ) - (A.q : ℤ) with hν
  have hF : Continuous (fun ρ : ℝ => ∑ j ∈ range n, A.ea a 0 (i0 + j) * (ρ : ℂ) ^ j) := by fun_prop
  have h0 : ∑ j ∈ range n, A.ea a 0 (i0 + j) * ((0 : ℝ) : ℂ) ^ j = A.ea a 0 i0 := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp
  have h1 : Tendsto (fun ρ : ℝ => A.evalAt a ρ / (ρ : ℂ) ^ ν) (𝓝[>] 0) (𝓝 (A.ea a 0 i0)) := by
    have := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [h0] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ' : (0 : ℝ) < ρ := hρ
    rw [evalAt_lead A a hlen1 hn hz hρ', mul_div_cancel_left₀ _
      (zpow_ne_zero _ (by exact_mod_cast hρ'.ne' : (ρ : ℂ) ≠ 0))]
  have h2 : Tendsto (fun ρ : ℝ => (Φ ρ - A.evalAt a ρ) / (ρ : ℂ) ^ ν) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, A.ord = ν + (k : ℤ) := ⟨(A.ord - ν).toNat, by omega⟩
    have hk0 : k ≠ 0 := by omega
    have hb : Tendsto (fun ρ : ℝ => (A.rem : ℝ) * ρ ^ k) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ρ : ℝ => (A.rem : ℝ) * ρ ^ k) (𝓝 0) (𝓝 ((A.rem : ℝ) * 0 ^ k)) :=
        (continuous_const.mul (continuous_pow k)).tendsto 0
      rw [zero_pow hk0, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    rw [norm_div, norm_czpow hρ.1, div_le_iff₀ (zpow_pos hρ.1 ν)]
    refine (hAb ρ ⟨hρ.1, hρ.2.le⟩).trans (le_of_eq ?_)
    rw [hk, zpow_add₀ hρ.1.ne', zpow_natCast]; ring
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun ρ => ?_
  rw [← add_div]; congr 1; ring

theorem log_split {z : ℂ} (hz : z ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (ν : ℤ) :
    Complex.log z = (ν : ℂ) * (Real.log ρ : ℂ) + Complex.log (z / (ρ : ℂ) ^ ν) := by
  have hr : 0 < ρ ^ ν := zpow_pos hρ ν
  have hρc : (ρ : ℂ) ^ ν ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hρ.ne')
  have e : z = ((ρ ^ ν : ℝ) : ℂ) * (z / (ρ : ℂ) ^ ν) := by
    push_cast; field_simp
  have hx : z / (ρ : ℂ) ^ ν ≠ 0 := div_ne_zero hz hρc
  conv_lhs => rw [e]
  rw [Complex.log_ofReal_mul hr hx, Real.log_zpow]; push_cast; ring

theorem evalAt_expand (P : LogLaurent) (pc : ℕ → ℕ → ℂ) {N : ℕ}
    (hN : ∀ m, m < P.coeffs.length → (P.ser m).len = N) (ρ : ℝ) :
    P.evalAt pc ρ = ∑ j ∈ range N, (ρ : ℂ) ^ ((j : ℤ) - (P.q : ℤ)) *
      (∑ m ∈ range P.coeffs.length, Polynomial.C (pc m j) * Polynomial.X ^ m).eval (Real.log ρ : ℂ) := by
  unfold LogLaurent.evalAt
  calc _ = ∑ m ∈ range P.coeffs.length, ∑ j ∈ range N,
        (Real.log ρ : ℂ) ^ m * (pc m j * (ρ : ℂ) ^ ((j : ℤ) - (P.q : ℤ))) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hN m (Finset.mem_range.mp hm), Finset.mul_sum]
    _ = ∑ j ∈ range N, ∑ m ∈ range P.coeffs.length,
        (Real.log ρ : ℂ) ^ m * (pc m j * (ρ : ℂ) ^ ((j : ℤ) - (P.q : ℤ))) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring

/-- `log` of a unit germ, as the primitive of `f'/f` (germ `B · AI`) with end constant `Log` of the leading ball.
(`Φ ρ ∈ slitPlane` on the segment makes `Log ∘ Φ` the primitive of `Φ'/Φ`; `Log(ρ^ν w) = ν log ρ + Log w`.) -/
theorem represents_log {S : ℕ} (hS : 0 < S) {A B AI : LogLaurent} {Φ Φ' : ℝ → ℂ}
    (hΦ : A.Represents S Φ) (hΦ' : B.Represents S Φ')
    (hder : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' ρ) ρ)
    (hslit : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, Φ ρ ∈ Complex.slitPlane)
    {m : ℚ} {i0 : ℕ} (hinv : A.inv? S m i0 = some AI)
    (hm : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (m : ℝ) * ρ ^ ((i0 : ℤ) - (A.q : ℤ)) ≤ ‖Φ ρ‖)
    (hlead : (i0 : ℤ) - (A.q : ℤ) < A.ord)
    {k N : ℕ} {lb : FBall} (hlb : FBall.log? S k N ((A.ser 0).get i0) = some lb)
    (hord : 0 ≤ (B.mul S AI).ord) :
    ((B.mul S AI).primitive lb).Represents S (fun ρ => Complex.log (Φ ρ)) := by
  have hΦ0 := hΦ
  obtain ⟨a, haE, hA0, hAc, hAb⟩ := hΦ
  obtain ⟨hlen1, hi0, hz⟩ := inv?_facts haE hinv
  obtain ⟨n, hn⟩ : ∃ n, (A.ser 0).len = i0 + n := ⟨(A.ser 0).len - i0, by omega⟩
  have hinvR := represents_inv hS hΦ0 hinv hm
  have hCR : (B.mul S AI).Represents S (fun ρ => Φ' ρ * (Φ ρ)⁻¹) := represents_mul hS hΦ' hinvR
  obtain ⟨a', hCe, hC0, hCc, hCb⟩ := hCR
  set C := B.mul S AI with hC
  set ν : ℤ := (i0 : ℤ) - (A.q : ℤ) with hν
  have hne : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, Φ ρ ≠ 0 := fun ρ hρ => Complex.slitPlane_ne_zero (hslit ρ hρ)
  have hGc : ContinuousOn (fun ρ => Complex.log (Φ ρ)) (Set.Ioc 0 1) := hAc.clog hslit
  have hGd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => Complex.log (Φ ρ)) (Φ' ρ * (Φ ρ)⁻¹) ρ := by
    intro ρ hρ
    have := (hder ρ hρ).clog_real (hslit ρ ⟨hρ.1, hρ.2.le⟩)
    simpa [div_eq_mul_inv] using this
  set Pf : ℝ → ℂ := C.primitiveFormal.evalAt (C.primCoeff a') with hPf
  have hHd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => Complex.log (Φ ρ) - Pf ρ)
      (Φ' ρ * (Φ ρ)⁻¹ - C.evalAt a' ρ) ρ :=
    fun ρ hρ => (hGd ρ hρ).sub (LogLaurent.hasDerivAt_primitive_evalAt' C a' hρ.1)
  obtain ⟨nC, hnC⟩ : ∃ k : ℕ, C.ord = k := ⟨C.ord.toNat, (Int.toNat_of_nonneg hord).symm⟩
  have hK : (0 : ℝ) ≤ C.rem := by exact_mod_cast hC0
  have hbd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ‖Φ' ρ * (Φ ρ)⁻¹ - C.evalAt a' ρ‖ ≤ (C.rem : ℝ) := by
    intro ρ hρ
    refine (hCb ρ ⟨hρ.1, hρ.2.le⟩).trans ?_
    rw [hnC, zpow_natCast]
    exact mul_le_of_le_one_right hK (pow_le_one₀ hρ.1.le hρ.2.le)
  have hlip : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      ‖(Complex.log (Φ v) - Pf v) - (Complex.log (Φ u) - Pf u)‖ ≤ (C.rem : ℝ) * ‖v - u‖ :=
    fun u hu v hv => (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ρ => Complex.log (Φ ρ) - Pf ρ) (f' := fun ρ => Φ' ρ * (Φ ρ)⁻¹ - C.evalAt a' ρ)
      (fun x hx => (hHd x hx).hasDerivWithinAt) hbd hu hv
  obtain ⟨c', hc'⟩ : ∃ c', Tendsto (fun ρ => Complex.log (Φ ρ) - Pf ρ) (𝓝[>] 0) (𝓝 c') := by
    set H : ℝ → ℂ := fun ρ => Complex.log (Φ ρ) - Pf ρ with hH
    have hcau : Cauchy (Filter.map H (𝓝[>] (0 : ℝ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      have hKp : (0 : ℝ) < (C.rem : ℝ) + 1 := by linarith
      set D : ℝ := ε / (2 * ((C.rem : ℝ) + 1)) with hD
      have hD0 : 0 < D := by positivity
      set δ : ℝ := min D 1 with hδ
      have hδ0 : 0 < δ := lt_min hD0 one_pos
      refine ⟨H '' Set.Ioo 0 δ, ?_, ?_⟩
      · refine Filter.mem_map.mpr ?_
        filter_upwards [Ioo_mem_nhdsGT hδ0] with ρ hρ using ⟨ρ, hρ, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        have hδ1 : δ ≤ 1 := min_le_right _ _
        have hδD : δ ≤ D := min_le_left _ _
        have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
        have hv1 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv.1, by linarith [hv.2]⟩
        have h1 := hlip v hv1 u hu1
        have hd : ‖u - v‖ < D := by
          rw [Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
        rw [dist_eq_norm]
        refine h1.trans_lt ?_
        calc (C.rem : ℝ) * ‖u - v‖ ≤ ((C.rem : ℝ) + 1) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
          _ < ((C.rem : ℝ) + 1) * D := mul_lt_mul_of_pos_left hd hKp
          _ = ε / 2 := by rw [hD]; field_simp
          _ < ε := by linarith
    obtain ⟨x, hx⟩ := CompleteSpace.complete hcau
    exact ⟨x, hx⟩
  -- the leading coefficient
  have hE := LogLaurent.encAll_ea haE
  obtain ⟨hw0s, hlbC⟩ := FBall.log?_sound hS (hE 0 i0) hlb
  have hQ := lead_ratio_tendsto hlen1 hn (by omega : 1 ≤ n) hz hAb hlead
  have hLogQ : Tendsto (fun ρ : ℝ => Complex.log (Φ ρ / (ρ : ℂ) ^ ν)) (𝓝[>] 0)
      (𝓝 (Complex.log (A.ea a 0 i0))) := ((continuousAt_clog hw0s).tendsto).comp hQ
  -- the expansion of the formal primitive
  set N : ℕ := max (C.maxLen + 1) (C.q + 1) with hNdef
  have hN : ∀ m, m < C.primitiveFormal.coeffs.length → (C.primitiveFormal.ser m).len = N := by
    intro m hm'
    rw [LogLaurent.primitive_len] at hm'
    exact LogLaurent.primitive_ser_len C hm'
  have hexp : ∀ ρ : ℝ, Pf ρ = ∑ j ∈ range N, (ρ : ℂ) ^ ((j : ℤ) - (C.q : ℤ)) *
      (∑ m ∈ range (C.coeffs.length + 1), Polynomial.C (C.primCoeff a' m j) * Polynomial.X ^ m).eval
        (Real.log ρ : ℂ) := by
    intro ρ
    have := evalAt_expand C.primitiveFormal (C.primCoeff a') hN ρ
    rwa [LogLaurent.primitive_len, LogLaurent.primitive_q] at this
  set p : ℕ → Polynomial ℂ := fun j =>
    (∑ m ∈ range (C.coeffs.length + 1), Polynomial.C (C.primCoeff a' m j) * Polynomial.X ^ m) -
      (if j = C.q then Polynomial.C (ν : ℂ) * Polynomial.X else 0) with hp
  have hqN : C.q < N := by omega
  have hsum : ∀ ρ : ℝ, ∑ j ∈ range N, (ρ : ℂ) ^ ((j : ℤ) - (C.q : ℤ)) * (p j).eval (Real.log ρ : ℂ) =
      Pf ρ - (ν : ℂ) * (Real.log ρ : ℂ) := by
    intro ρ
    have e1 : ∀ j, (p j).eval (Real.log ρ : ℂ) =
        (∑ m ∈ range (C.coeffs.length + 1), Polynomial.C (C.primCoeff a' m j) * Polynomial.X ^ m).eval
          (Real.log ρ : ℂ) - (if j = C.q then (ν : ℂ) * (Real.log ρ : ℂ) else 0) := by
      intro j
      simp only [hp, Polynomial.eval_sub]
      split_ifs <;> simp
    simp_rw [e1, mul_sub, Finset.sum_sub_distrib]
    rw [← hexp ρ]
    congr 1
    simp [mul_ite, Finset.sum_ite_eq', hqN]
  have hT : Tendsto (fun ρ : ℝ => ∑ j ∈ range N, (ρ : ℂ) ^ ((j : ℤ) - (C.q : ℤ)) *
      (p j).eval (Real.log ρ : ℂ)) (𝓝[>] 0) (𝓝 (Complex.log (A.ea a 0 i0) - c')) := by
    refine (hLogQ.sub hc').congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    rw [hsum ρ]
    have := log_split (hne ρ ⟨hρ.1, hρ.2.le⟩) hρ.1 ν
    rw [this]; ring
  obtain ⟨-, hq⟩ := LogLaurent.expansion_unique N C.q p _ hT
  have hpq := hq hqN
  have h0 : (p C.q).eval 0 = 0 := by
    simp only [hp, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, if_true, Polynomial.eval_zero]
    rw [Finset.sum_range_succ']
    simp [LogLaurent.primCoeff]
  rw [hpq, Polynomial.eval_C] at h0
  have hc : c' = Complex.log (A.ea a 0 i0) := by
    have := h0; linear_combination -this
  have hprim : C.PrimitiveOf S (fun ρ => Φ' ρ * (Φ ρ)⁻¹) (fun ρ => Complex.log (Φ ρ)) lb :=
    ⟨hGc, hGd, a', ⟨hCe, hC0, hCc, hCb⟩, Complex.log (A.ea a 0 i0), hlbC, by rw [← hc]; exact hc'⟩
  exact represents_primitive hS hprim hord

/-- d/dρ closure on the explicit part: the formal derivative is the derivative (the remainder of a derivative is
never needed: derivatives enter through primitives, `represents_primitive`). -/
theorem hasDerivAt_evalAt (A : LogLaurent) (a : ℕ → ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (A.evalAt a) (A.derivExplicit.evalAt (A.derivCoeff a) ρ) ρ := by
  rw [LogLaurent.evalAt_deriv_eq]
  exact LogLaurent.hasDerivAt_evalAt_aux A a hρ

/-- the formal primitive is a primitive of the explicit part (pure algebra, no remainder). -/
theorem hasDerivAt_primitive_evalAt (A : LogLaurent) (a : ℕ → ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (A.primitiveFormal.evalAt (A.primCoeff a)) (A.evalAt a ρ) ρ :=
  LogLaurent.hasDerivAt_primitive_evalAt' A a hρ

/-! ## 4. The finite-part theorem -/


/-- the conclusion of the finite-part theorem. -/
def FPEncl (S e : ℕ) (lc : FBall) (A : LogLaurent) (I : ℝ → ℂ) : Prop :=
  ∃ (Q : List (Polynomial ℂ)) (L : ℂ), HasFinitePartLogE e I Q L ∧ (A.finitePartBall S e lc).Contains S L

/-- The finite part is unique (including the principal part). -/
theorem hasFinitePartLogE_unique {e : ℕ} (he : 0 < e) {I : ℝ → ℂ} {Q Q' : List (Polynomial ℂ)} {L L' : ℂ}
    (h : HasFinitePartLogE e I Q L) (h' : HasFinitePartLogE e I Q' L') :
    L = L' ∧ ∀ l, Q.getD l 0 = Q'.getD l 0 := by
  obtain ⟨h0, hT⟩ := h
  obtain ⟨h0', hT'⟩ := h'
  have hS : ∀ (R : List (Polynomial ℂ)) (ε : ℝ), ∑ l ∈ range R.length, Complex.log (ε : ℂ) ^ l *
      (R.getD l 0).eval (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) =
      LogLaurent.evR (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) (Complex.log (ε : ℂ)) (LogLaurent.listPoly R) := by
    intro R ε
    rw [LogLaurent.evR_listPoly]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hlim : Tendsto (fun ε : ℝ => LogLaurent.evR (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) (Complex.log (ε : ℂ))
      (LogLaurent.listPoly Q' - LogLaurent.listPoly Q)) (𝓝[>] 0) (𝓝 (L - L')) := by
    refine (hT.sub hT').congr fun ε => ?_
    rw [map_sub, ← hS Q, ← hS Q']; ring
  obtain ⟨h1, h2⟩ := LogLaurent.poly_expansion_unique he _ hlim
  have hq : ∀ R : List (Polynomial ℂ), R.headD 0 = R.getD 0 0 := by intro R; cases R <;> simp
  rw [hq] at h0 h0'
  have hLL : L = L' := by
    rw [Polynomial.coeff_sub, LogLaurent.coeff_listPoly, LogLaurent.coeff_listPoly, Polynomial.coeff_sub, h0, h0'] at h2
    simp at h2
    exact (sub_eq_zero.mp h2.symm)
  refine ⟨hLL, fun l => ?_⟩
  have hD : (LogLaurent.listPoly Q' - LogLaurent.listPoly Q).coeff l = 0 := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    by_cases hlk : (l, k) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlk
      rw [h2, hLL]; ring
    · exact h1 l k hlk
  rw [Polynomial.coeff_sub, LogLaurent.coeff_listPoly, LogLaurent.coeff_listPoly] at hD
  exact (sub_eq_zero.mp hD).symm


/-- THE theorem: the finite part of the integral over a chart segment of a represented integrand exists (any
ramification `e`, any logarithmic degree) and is enclosed by `constant term of the formal primitive minus the
primitive at the cut-off` plus the remainder ball. -/
theorem finitePart_of_represents {S : ℕ} (hS : 0 < S) {A : LogLaurent} {g : ℝ → ℂ}
    (hg : A.Represents S g) (hord : 0 ≤ A.ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {lc : FBall} (hlc : lc.Contains S (Real.log c)) {I : ℝ → ℂ} (hI : CutoffIntegral e c I g) :
    FPEncl S e lc A I := by
  obtain ⟨a, hgb⟩ := hg
  obtain ⟨Q, hQ⟩ := LogLaurent.finitePart_explicit hgb hord he hc hI
  refine ⟨Q, _, hQ, ?_⟩
  exact LogLaurent.finitePartBall_contains_L hS hgb hord he hlc


theorem finitePart_of_represents_simple {S : ℕ} (hS : 0 < S) {A : LogLaurent} {g : ℝ → ℂ}
    (hg : A.Represents S g) (hord : 0 ≤ A.ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {lc : FBall} (hlc : lc.Contains S (Real.log c)) {I : ℝ → ℂ} (hI : CutoffIntegral e c I g)
    (hchk : A.logFreeCheck = true) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE e I P r L ∧ (A.finitePartBall S e lc).Contains S L := by
  obtain ⟨a, hgb⟩ := hg
  obtain ⟨h1, h2⟩ := LogLaurent.logFreeCheck_sound hS hchk hgb.1
  refine ⟨LogLaurent.simpleP A a e c, -(A.primCoeff a 1 A.q * (e : ℂ)⁻¹), _, ⟨?_, ?_⟩,
    LogLaurent.finitePartBall_contains_L hS hgb hord he hlc⟩
  · unfold LogLaurent.simpleP
    rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
    exact neg_eq_zero.mpr (Finset.sum_eq_zero fun i hi => by
      have : A.q - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm this])
  · refine (LogLaurent.finitePart_tendsto hgb hord he hc hI).congr fun ε => ?_
    rw [LogLaurent.evR_Q_simple A a e c h1 h2]
    ring

/-! ### Differentiability of the finite part in a parameter -/

theorem primCoeff_differentiableAt (A : LogLaurent) (a : ℝ → ℕ → ℕ → ℂ) {x₀ : ℝ}
    (ha : ∀ l i, DifferentiableAt ℝ (fun x => a x l i) x₀) (m i : ℕ) :
    DifferentiableAt ℝ (fun x => A.primCoeff (a x) m i) x₀ := by
  have key : ∀ (c : ℂ) (b : Prop) [Decidable b] (l j : ℕ),
      DifferentiableAt ℝ (fun x => c * (if b then a x l j else 0)) x₀ := by
    intro c b _ l j
    by_cases hb : b
    · simp only [hb, if_true]; exact (ha l j).const_mul c
    · simp only [hb, if_false, mul_zero]; exact differentiableAt_const _
  by_cases hi : i = 0
  · simp [LogLaurent.primCoeff, hi]
  · by_cases hs : (i : ℤ) - (A.q : ℤ) = 0
    · by_cases h1 : 1 ≤ m
      · by_cases hb : i - 1 < (A.ser (m - 1)).len
        · simp only [LogLaurent.primCoeff, if_neg hi, hs, h1, hb, if_true]
          exact (ha _ _).div_const _
        · simp only [LogLaurent.primCoeff, if_neg hi, hs, h1, hb, if_true, if_false, zero_div]
          exact differentiableAt_const _
      · simp only [LogLaurent.primCoeff, if_neg hi, hs, h1, if_true, if_false]
        exact differentiableAt_const _
    · simp only [LogLaurent.primCoeff, if_neg hi, hs, if_false]
      exact DifferentiableAt.fun_sum fun l _ => key _ _ l (i - 1)

theorem fpCoeff_differentiableAt (A : LogLaurent) (a : ℝ → ℕ → ℕ → ℂ) (e : ℕ) (c : ℝ) {x₀ : ℝ}
    (ha : ∀ l i, DifferentiableAt ℝ (fun x => a x l i) x₀) :
    DifferentiableAt ℝ (fun x => LogLaurent.fpCoeff A (a x) e c) x₀ := by
  unfold LogLaurent.fpCoeff
  exact (DifferentiableAt.fun_sum fun i _ => primCoeff_differentiableAt A a ha 0 i).sub
    (DifferentiableAt.fun_sum fun m _ => (primCoeff_differentiableAt A a ha m A.q).mul_const _)

/-- the finite part of a represented germ depends differentiably on a parameter when the explicit-part
coefficients do and the remainder integral does (the remainder integral is differentiable under a uniform
bound by `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem finitePart_differentiable_of_coeffs (A : LogLaurent) (a : ℝ → ℕ → ℕ → ℂ) (g : ℝ → ℝ → ℂ) (e : ℕ)
    (c : ℝ) {x₀ : ℝ} (ha : ∀ l i, DifferentiableAt ℝ (fun x => a x l i) x₀)
    (hrem : DifferentiableAt ℝ (fun x => LogLaurent.fpRem A (a x) (g x)) x₀) :
    DifferentiableAt ℝ (fun x => LogLaurent.fpCoeff A (a x) e c + LogLaurent.fpRem A (a x) (g x)) x₀ :=
  (fpCoeff_differentiableAt A a e c ha).add hrem


/-- the finite part IS the explicit coefficient formula: any finite part of the integral equals
`fpCoeff + fpRem` (a finite combination of the explicit-part coefficients plus the remainder integral) -/
theorem finitePart_eq_coeff_formula {S : ℕ} {A : LogLaurent} {a : ℕ → ℕ → ℂ} {g : ℝ → ℂ}
    (hg : A.RepresentsBy S a g) (hord : 0 ≤ A.ord) {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c)
    {I : ℝ → ℂ} (hI : CutoffIntegral e c I g) {Q : List (Polynomial ℂ)} {L : ℂ}
    (h : HasFinitePartLogE e I Q L) : L = LogLaurent.fpCoeff A a e c + LogLaurent.fpRem A a g := by
  obtain ⟨Q', hQ'⟩ := LogLaurent.finitePart_explicit hg hord he hc hI
  exact (hasFinitePartLogE_unique he h hQ').1

#print axioms hasFinitePartLogE_unique
#print axioms finitePart_eq_coeff_formula
#print axioms finitePart_of_represents
#print axioms finitePart_of_represents_simple
#print axioms represents_mul
#print axioms represents_primitive
#print axioms represents_inv
#print axioms represents_log
#print axioms hasFinitePartE_iff_logE

end CatalanCore.Uniform.Decay.Machine.Eval
