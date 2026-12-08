module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

/-!
# HOL(a) inputs: recurrences, operators, designs, local expansions (ledger entry C07)

General over a field `K` (characteristic 0 where stated).  Formal counterpart of the input of
`readoff/universal/hol.py` (`describe`, `from_recurrence`): a P-recursive sequence, a D-finite
operator, and the design `(ϱ, jet operator, free constants)` read by the functional `Φ_X`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- A P-recursive recurrence `Σ_{i ≤ d} P_i(k) a_{k+i} = 0` for `k ≥ ks`. -/
structure Recurrence (K : Type*) [Field K] where
  d : ℕ
  P : Fin (d + 1) → K[X]
  ks : ℕ := 0

/-- `a : ℕ → K` solves the recurrence. -/
def Recurrence.Solves (R : Recurrence K) (a : ℕ → K) : Prop :=
  ∀ k, R.ks ≤ k → ∑ i : Fin (R.d + 1), (R.P i).eval (k : K) * a (k + i) = 0

/-- A D-finite operator `Σ_{i ≤ r} A_i(x) ∂^i`. -/
structure DOperator (K : Type*) [Field K] where
  r : ℕ
  A : Fin (r + 1) → K[X]

/-- The jet operator `Σ_{j ≤ J} c_j D^j / j!`. -/
structure JetOperator (K : Type*) [Field K] where
  J : ℕ
  c : Fin (J + 1) → K

/-- The design of C48: the rational function `ϱ`, the test degree `d`, the jet operator. -/
structure Design (K : Type*) [Field K] where
  rho : RatFunc K
  d : ℕ
  jet : JetOperator K

/-- The shifted Taylor expansion of a rational function at `a`: a Laurent series in `u = t - a`. -/
def locExp (F : RatFunc K) (a : K) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K ((F.num.comp (X + C a) : K[X]) : PowerSeries K) /
  HahnSeries.ofPowerSeries ℤ K ((F.denom.comp (X + C a) : K[X]) : PowerSeries K)

/-- The coefficient of `(t - a)^n` in the local expansion of `F` at `a`. -/
def laurCoeff (F : RatFunc K) (a : K) (n : ℤ) : K := (locExp F a).coeff n

/-- The pole order of `F` at `a` (`m_a`), the multiplicity of `a` as a root of the denominator. -/
def poleOrder (F : RatFunc K) (a : K) : ℕ := F.denom.rootMultiplicity a

/-- The generalised binomial coefficient `binom(-m, j) = (-1)^j C(m + j - 1, j)` as a field element. -/
def negBinom (m j : ℕ) : K := (-1) ^ j * ((Nat.choose (m + j - 1) j : ℕ) : K)

/-- The free constants `X_s` (`s ≥ 1`: the value of the polylogarithmic constant of weight `s`). -/
abbrev FreeConsts (K : Type*) := ℕ → K

/-- The local form of the functional `Φ_X` at `a` on the rational function `F`:
`Σ_{m ≥ 1} [(t-a)^{-m}]F · Σ_j c_j binom(-m, j) X_{m+j}` (`D^j/j! (t-a)^{-m} = binom(-m,j) (t-a)^{-m-j}`). -/
def phiLocal (jet : JetOperator K) (X : FreeConsts K) (F : RatFunc K) (a : K) : K :=
  ∑ m ∈ Finset.Icc 1 (poleOrder F a), laurCoeff F a (-(m : ℤ)) *
    ∑ j : Fin (jet.J + 1), jet.c j * negBinom m j * X (m + j)

/-- `Φ_X` on `F`, summing over a finite set `S` of positions containing every pole. -/
def phi (jet : JetOperator K) (X : FreeConsts K) (S : Finset K) (F : RatFunc K) : K :=
  ∑ a ∈ S, phiLocal jet X F a

section Theta
open PowerSeries

structure ThetaOperator (K : Type*) [Field K] where
  r : ℕ
  a : Fin (r + 1) → K[X]

def theta : PowerSeries K →ₗ[K] PowerSeries K :=
  (LinearMap.mulLeft K (PowerSeries.X : PowerSeries K)) ∘ₗ (PowerSeries.derivative (R := K)).toLinearMap

lemma coeff_theta (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : K) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [theta]
  | succ m =>
    simp [theta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    ring

def thetaFall : ℕ → PowerSeries K →ₗ[K] PowerSeries K
  | 0 => LinearMap.id
  | i + 1 => thetaFall i ∘ₗ (theta - (i : K) • LinearMap.id)

lemma coeff_thetaFall (i : ℕ) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (thetaFall i f) = (∏ j ∈ Finset.range i, ((n : K) - j)) * PowerSeries.coeff n f := by
  induction i generalizing f with
  | zero => simp [thetaFall]
  | succ i ih =>
    simp only [thetaFall, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ih, map_sub, coeff_theta, Finset.prod_range_succ]
    simp only [map_smul, smul_eq_mul]
    ring

abbrev Dd : Module.End K (PowerSeries K) := (PowerSeries.derivative (R := K)).toLinearMap

lemma Dd_X_mul (g : PowerSeries K) :
    Dd (PowerSeries.X * g) = g + PowerSeries.X * Dd g := by
  simp [Dd, Derivation.leibniz]
  ring

lemma Dd_pow_succ (i : ℕ) (g : PowerSeries K) : (Dd ^ (i + 1)) g = Dd ((Dd ^ i) g) := by
  rw [pow_succ' Dd i]; rfl

lemma Dd_pow_X_mul (i : ℕ) (g : PowerSeries K) :
    (Dd ^ (i + 1)) (PowerSeries.X * g) =
      PowerSeries.X * (Dd ^ (i + 1)) g + ((i + 1 : ℕ) : K) • (Dd ^ i) g := by
  induction i with
  | zero => simp [Dd_X_mul]; ring
  | succ i ih =>
    rw [Dd_pow_succ (i + 1), ih, map_add, map_smul, Dd_X_mul, ← Dd_pow_succ i, ← Dd_pow_succ (i + 1)]
    have : ((i + 1 + 1 : ℕ) : K) • (Dd ^ (i + 1)) g = (Dd ^ (i + 1)) g + ((i + 1 : ℕ) : K) • (Dd ^ (i + 1)) g := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [this]; abel

lemma Dd_pow_succ' (i : ℕ) (g : PowerSeries K) : (Dd ^ (i + 1)) g = (Dd ^ i) (Dd g) := by
  rw [pow_succ Dd i]; rfl

lemma X_pow_mul_Dd_pow (i : ℕ) (f : PowerSeries K) :
    (PowerSeries.X : PowerSeries K) ^ i * (Dd ^ i) f = thetaFall i f := by
  induction i generalizing f with
  | zero => simp [thetaFall]
  | succ i ih =>
    have hθ : theta f = PowerSeries.X * Dd f := rfl
    simp only [thetaFall, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    rw [← ih, hθ, map_sub, map_smul]
    cases i with
    | zero => simp
    | succ j =>
      rw [Dd_pow_X_mul j (Dd f), ← Dd_pow_succ' (j + 1) f, ← Dd_pow_succ' j f]
      simp only [add_sub_cancel_right, pow_succ]; ring

lemma aeval_theta_descPochhammer (i : ℕ) :
    Polynomial.aeval (theta : Module.End K (PowerSeries K)) (descPochhammer K i) = thetaFall i := by
  induction i with
  | zero => simp [thetaFall]; rfl
  | succ i ih =>
    rw [descPochhammer_succ_right, map_mul, ih]
    ext f : 1
    simp [thetaFall, sub_eq_add_neg]
    rw [← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]

def ThetaOperator.apply (L : ThetaOperator K) (f : PowerSeries K) : PowerSeries K :=
  ∑ l : Fin (L.r + 1), ((L.a l : K[X]) : PowerSeries K) * ((theta : Module.End K (PowerSeries K)) ^ (l : ℕ)) f

def DOperator.apply (L : DOperator K) (f : PowerSeries K) : PowerSeries K :=
  ∑ i : Fin (L.r + 1), ((L.A i : K[X]) : PowerSeries K) * (Dd ^ (i : ℕ)) f

def DOperator.toTheta (L : DOperator K) (B : Fin (L.r + 1) → K[X]) : ThetaOperator K where
  r := L.r
  a l := ∑ i : Fin (L.r + 1), B i * Polynomial.C ((descPochhammer K i).coeff l)

theorem DOperator.toTheta_apply (L : DOperator K) (B : Fin (L.r + 1) → K[X])
    (hB : ∀ i : Fin (L.r + 1), L.A i = Polynomial.X ^ (i : ℕ) * B i) (f : PowerSeries K) :
    (L.toTheta B).apply f = L.apply f := by
  have key : ∀ i : Fin (L.r + 1),
      ∑ l : Fin (L.r + 1), (((descPochhammer K i).coeff l : K) • (theta ^ (l : ℕ) : Module.End K (PowerSeries K)) f)
        = thetaFall i f := by
    intro i
    rw [← aeval_theta_descPochhammer, Polynomial.aeval_eq_sum_range' (n := L.r + 1)]
    · simp [LinearMap.sum_apply, Finset.sum_range]
    · have := descPochhammer_natDegree K i
      have := i.2
      omega
  unfold ThetaOperator.apply DOperator.apply DOperator.toTheta
  push_cast
  have hc : ∀ (s : Finset (Fin (L.r + 1))) (g : Fin (L.r + 1) → K[X]),
      ((∑ i ∈ s, g i : K[X]) : PowerSeries K) = ∑ i ∈ s, (g i : PowerSeries K) :=
    fun s g => map_sum (Polynomial.coeToPowerSeries.ringHom (R := K)) _ _
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ((Polynomial.X ^ (i : ℕ) * B i : K[X]) : PowerSeries K) * (Dd ^ (i : ℕ)) f =
      (B i : PowerSeries K) * thetaFall i f := by
    rw [← X_pow_mul_Dd_pow]; push_cast; ring
  rw [hB i, e1, ← key i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  rw [mul_assoc, PowerSeries.smul_eq_C_mul]

end Theta

end

end CatalanCore.Uniform.Content.Generic.HOL
