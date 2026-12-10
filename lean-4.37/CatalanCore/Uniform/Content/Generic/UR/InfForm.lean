module

public import CatalanCore.Uniform.Content.Generic.UR.LocalForm
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The form `ℒ_∞` at infinity as a defined form (spec C3)

For a weight `R = num / den` (`Conf.num`, `Conf.den`, `den` monic) and a polynomial test function `g`,
`g R = Poly(g R) + (principal parts at the finite poles)`, `Poly(gR) = (g · num) /ₘ den`
(`Conf.poly`, linear in `g`; `Conf.poly_spec`).  The construction's value is
`Λ(gR) = Σ_P ℒ_P(g) + ℒ_∞(g)`, `ℒ_∞ = Λ_c ∘ Poly` (`infForm`): `Λ_c` is the functional of the
coefficient `c` on polynomials, given by its moments (`Lc`):
* `InfKind.twisted z` (`z ≠ 1`): the Eulerian moments `Σ_{k≥0} z^k k^d = 𝒜_d(z)/(1 − z)^{d+1}`
  (`eulerMom`, recursion `eulerMom_rec`), shifted to the start `k₀` (`z^{k₀} Λ_z(P(· + k₀))`);
* `InfKind.moments μ`: any moment sequence, `Λ_c = Lc μ`.  The umbral polynomial part of the umbral roots
  is of this kind (`HOL/Umbral`: `μ = umbralMoment K J`, Lai (1));
* `InfKind.bernoulliTau B` (`z = 1`): the form `P ↦ L(D^{J−1} P)`, `L(x^d) = B_d` of the one-sided sum at
  `z = 1` (not the umbral polynomial part);
* `InfKind.decaying`: `0`.
Every kind is a moment functional (`InfKind.functional_eq_Lc`): `decaying` is the zero sequence
(`decaying_eq_moments`), `twisted z` has the moments `twistedMoment` (the Eulerian moments for `J = 0`,
`k₀ = 0`, `twistedMoment_zero_zero`).
Lean normalisation: `D^J` without `1/J!`, as `jetWeight`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset

noncomputable section

variable {K : Type*} [Field K]

/-! ### The polynomial part of `g R` -/

/-- The numerator of the weight `R`: the zeros. -/
def Conf.num (conf : Conf) : K[X] := ∏ b ∈ conf.pts, (X - C (b : K)) ^ (conf.ord b).toNat

/-- The denominator of the weight `R`: the poles. -/
def Conf.den (conf : Conf) : K[X] := ∏ b ∈ conf.pts, (X - C (b : K)) ^ (-(conf.ord b)).toNat

lemma Conf.den_monic (conf : Conf) : (Conf.den (K := K) conf).Monic :=
  monic_prod_of_monic _ _ fun b _ => (monic_X_sub_C (b : K)).pow _

lemma divByMonic_add' {q : K[X]} (hq : q.Monic) (f g : K[X]) :
    (f + g) /ₘ q = f /ₘ q + g /ₘ q := by
  have h1 := modByMonic_add_div f q
  have h2 := modByMonic_add_div g q
  have hd : degree (f %ₘ q + g %ₘ q) < degree q :=
    lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (degree_modByMonic_lt f hq) (degree_modByMonic_lt g hq))
  exact (div_modByMonic_unique (f /ₘ q + g /ₘ q) (f %ₘ q + g %ₘ q) hq
    ⟨by linear_combination h1 + h2, hd⟩).1

lemma divByMonic_smul' {q : K[X]} (hq : q.Monic) (a : K) (f : K[X]) :
    (a • f) /ₘ q = a • (f /ₘ q) := by
  have h1 := modByMonic_add_div f q
  have hd : degree (a • (f %ₘ q)) < degree q :=
    lt_of_le_of_lt (degree_smul_le _ _) (degree_modByMonic_lt f hq)
  refine (div_modByMonic_unique (a • (f /ₘ q)) (a • (f %ₘ q)) hq ⟨?_, hd⟩).1
  have key : a • f = a • (f %ₘ q) + q * (a • (f /ₘ q)) := by
    conv_lhs => rw [← h1]
    rw [smul_add, mul_smul_comm]
  exact key.symm

/-- **The polynomial part `Poly(g R)`** of `g · R`, `R = num/den`: the quotient of `g · num` by `den`. -/
def Conf.poly (conf : Conf) : K[X] →ₗ[K] K[X] where
  toFun g := (g * conf.num) /ₘ conf.den
  map_add' f g := by
    rw [add_mul]
    exact divByMonic_add' conf.den_monic _ _
  map_smul' a f := by
    simp only [RingHom.id_apply, smul_mul_assoc]
    exact divByMonic_smul' conf.den_monic a _

lemma Conf.poly_apply (conf : Conf) (g : K[X]) : conf.poly g = (g * conf.num) /ₘ conf.den := rfl

/-- **Partial fractions**: `g · num = Poly(gR) · den + (g · num) %ₘ den`, the proper part having degree
`< deg den`. -/
theorem Conf.poly_spec (conf : Conf) (g : K[X]) :
    g * conf.num = conf.poly g * conf.den + (g * conf.num) %ₘ conf.den := by
  have := modByMonic_add_div (g * conf.num) conf.den
  rw [Conf.poly_apply]
  linear_combination -this

lemma Conf.degree_proper_lt (conf : Conf) (g : K[X]) :
    degree ((g * conf.num) %ₘ conf.den) < degree (conf.den : K[X]) :=
  degree_modByMonic_lt _ conf.den_monic

/-! ### The moments and the functional `Λ_c` -/

/-- The Eulerian moments `m_d = Σ_{k ≥ 0} z^k k^d = 𝒜_d(z)/(1 − z)^{d+1}` (`z ≠ 1`), by the relation
`(1 − z) m_d = [d = 0] + z Σ_{i<d} C(d,i) m_i` (shift `k ↦ k + 1`). -/
def eulerMom (z : K) (d : ℕ) : K :=
  ((if d = 0 then 1 else 0) + z * ∑ i : Fin d, ((d.choose i : ℕ) : K) * eulerMom z i) / (1 - z)
termination_by d
decreasing_by exact i.2

theorem eulerMom_rec {z : K} (hz : z ≠ 1) (d : ℕ) :
    (1 - z) * eulerMom z d =
      (if d = 0 then 1 else 0) + z * ∑ i ∈ range d, ((d.choose i : ℕ) : K) * eulerMom z i := by
  have h1 : (1 : K) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [eulerMom, mul_div_cancel₀ _ h1]
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun i => ((d.choose i : ℕ) : K) * eulerMom z i) d

theorem eulerMom_zero {z : K} (hz : z ≠ 1) : eulerMom z 0 = 1 / (1 - z) := by
  rw [eulerMom]
  simp

/-- The functional on polynomials with moments `μ`: `Λ_c(P) = Σ_d P_d μ_d`. -/
def Lc (μ : ℕ → K) : PolyForm K := Polynomial.lsum fun d => LinearMap.toSpanSingleton K K (μ d)

theorem Lc_X_pow (μ : ℕ → K) (d : ℕ) : Lc μ ((X : K[X]) ^ d) = μ d := by
  rw [← monomial_one_right_eq_X_pow, Lc, lsum_apply]
  simp [sum_monomial_index]

theorem Lc_apply (μ : ℕ → K) (P : K[X]) :
    Lc μ P = ∑ d ∈ range (P.natDegree + 1), P.coeff d * μ d := by
  rw [Lc, lsum_apply, Polynomial.sum_over_range]
  · simp
  · intro n; simp

/-! ### `ℒ_∞ = Λ_c ∘ Poly` -/

/-- The kind of the polynomial part (spec §1.2, §1.3 "the point ∞"):
* `decaying`: no polynomial part;
* `twisted z` (`z ≠ 1`): the Eulerian moments of `Σ z^k k^d`, shifted to the start;
* `moments μ`: **a moment sequence** `μ(t^e)`, any `μ : ℕ → K`; the functional is `Lc μ`.  This is the umbral
  polynomial part (Lai (1): `μ(t^e) = (−1)^e B_{2e+2} ∏ (2e + k)/J!`, the design's own moments, in the spine
  variable `t`), which is not of the form `L ∘ D^{J−1}`: `μ(1) = (J + 1)/12 ≠ 0` while `D^{J−1} 1 = 0` for
  `J ≥ 2`;
* `bernoulliTau B` (`z = 1`): the form `τ_J(P) = L(D^{J−1} P)`, `L(x^d) = B_d`, of the one-sided sum
  `Σ_{k≥k₀} D^J g(k)` at `z = 1` ([F1] Prop 2.3; [ADD] A.3).  It is **not** the umbral polynomial part of
  the umbral roots. -/
inductive InfKind (K : Type*)
  | decaying
  | twisted (z : K)
  | moments (μ : ℕ → K)
  | bernoulliTau (B : ℕ → K)

/-- The functional `Λ_c` on polynomials, jet order `J`, start `k₀`:
decaying `0`; twisted `P ↦ z^{k₀} Λ_z((D^J P)(· + k₀))`; moments `Lc μ`; bernoulliTau `P ↦ L(D^{J−1} P)`
(`J − 1` truncated: `J = 0` gives `L(P)`). -/
def InfKind.functional : InfKind K → ℕ → ℤ → PolyForm K
  | .decaying, _, _ => 0
  | .twisted z, J, k₀ =>
      (z ^ k₀) • ((Lc (eulerMom z)) ∘ₗ (taylor (k₀ : K)) ∘ₗ ((derivative : K[X] →ₗ[K] K[X]) ^ J))
  | .moments μ, _, _ => Lc μ
  | .bernoulliTau B, J, _ => (Lc B) ∘ₗ ((derivative : K[X] →ₗ[K] K[X]) ^ (J - 1))

/-- A linear form on `K[X]` is the form `Lc` of its values on the monomials. -/
theorem Lc_eq_of_X_pow (f : PolyForm K) : Lc (fun d => f ((X : K[X]) ^ d)) = f := by
  refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
  simp [Lc_X_pow, monomial_one_right_eq_X_pow]

/-- **Every kind is a moment functional**: `functional = Lc μ` for the moments `μ(t^d) = functional(t^d)`. -/
theorem InfKind.functional_eq_Lc (kind : InfKind K) (J : ℕ) (k₀ : ℤ) :
    kind.functional J k₀ = Lc (fun d => kind.functional J k₀ ((X : K[X]) ^ d)) :=
  (Lc_eq_of_X_pow _).symm

/-- The moments of the twisted kind: `μ(t^d) = z^{k₀} Λ_z((D^J t^d)(· + k₀))`. -/
def twistedMoment (z : K) (J : ℕ) (k₀ : ℤ) (d : ℕ) : K :=
  (InfKind.twisted z).functional J k₀ ((X : K[X]) ^ d)

/-- **`twisted z` is the moment kind of its moments**; without jet or start these are the Eulerian moments. -/
theorem InfKind.twisted_eq_moments (z : K) (J : ℕ) (k₀ : ℤ) :
    (InfKind.twisted z).functional J k₀ = (InfKind.moments (twistedMoment z J k₀)).functional J k₀ :=
  InfKind.functional_eq_Lc _ J k₀

theorem twistedMoment_zero_zero (z : K) (d : ℕ) : twistedMoment z 0 0 d = eulerMom z d := by
  simp [twistedMoment, InfKind.functional, Lc_X_pow]

/-- **`decaying` is the moment kind of the zero sequence.** -/
theorem InfKind.decaying_eq_moments (J : ℕ) (k₀ : ℤ) :
    (InfKind.decaying (K := K)).functional J k₀ = (InfKind.moments (fun _ => (0 : K))).functional J k₀ := by
  ext g
  simp [InfKind.functional, Lc_apply]

/-- The `bernoulliTau` kind is the moment kind of its moments `τ_J(t^d)`. -/
theorem InfKind.bernoulliTau_eq_moments (B : ℕ → K) (J : ℕ) (k₀ : ℤ) :
    (InfKind.bernoulliTau B).functional J k₀ =
      (InfKind.moments (fun d => (InfKind.bernoulliTau B).functional J k₀ ((X : K[X]) ^ d))).functional
        J k₀ :=
  InfKind.functional_eq_Lc _ J k₀

/-- **`ℒ_∞ := Λ_c ∘ Poly`** of the weight `conf` (spec C3): the value of the construction on the
polynomial part of `g R`. -/
def infForm (kind : InfKind K) (J : ℕ) (k₀ : ℤ) (conf : Conf) : PolyForm K :=
  (kind.functional J k₀) ∘ₗ conf.poly

@[simp] theorem infForm_decaying (J : ℕ) (k₀ : ℤ) (conf : Conf) :
    infForm (K := K) .decaying J k₀ conf = 0 := by
  ext g
  simp [infForm, InfKind.functional]

lemma derivative_pow_apply (J : ℕ) (P : K[X]) :
    ((derivative : K[X] →ₗ[K] K[X]) ^ J) P = derivative^[J] P := by
  induction J generalizing P with
  | zero => rfl
  | succ J ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    rw [Function.iterate_succ_apply]

/-- A twisted functional kills polynomials of degree `< J` (`D^J` annihilates them). -/
theorem twisted_functional_of_degree_lt (z : K) (J : ℕ) (k₀ : ℤ) {P : K[X]} (hP : P.natDegree < J) :
    (InfKind.twisted z).functional J k₀ P = 0 := by
  simp only [InfKind.functional, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [derivative_pow_apply, iterate_derivative_eq_zero hP]
  simp

/-- A `bernoulliTau` functional kills polynomials of degree `< J − 1`. -/
theorem bernoulliTau_functional_of_degree_lt (B : ℕ → K) (J : ℕ) (k₀ : ℤ) {P : K[X]}
    (hP : P.natDegree < J - 1) : (InfKind.bernoulliTau B).functional J k₀ P = 0 := by
  simp only [InfKind.functional, LinearMap.comp_apply]
  rw [derivative_pow_apply, iterate_derivative_eq_zero hP]
  simp

/-- **Decaying families have no polynomial part** (F1 audit A1): if `deg Poly(g R) < J` the twisted
`ℒ_∞` vanishes on `g`. -/
theorem infForm_twisted_eq_zero (z : K) (J : ℕ) (k₀ : ℤ) (conf : Conf) {g : K[X]}
    (hg : (conf.poly g).natDegree < J) : infForm (.twisted z) J k₀ conf g = 0 :=
  twisted_functional_of_degree_lt z J k₀ hg


/-- **The decay condition** of a weight: `deg (g R) = deg g + deg num − deg den ≤ J − 2` for every test
function of degree `≤ d` ([F1] audit A1; the spec's `deg (R φ^{2h−2}) ≤ J − 2`). -/
def Conf.Decaying (conf : Conf) (J d : ℕ) : Prop :=
  d + (Conf.num (K := K) conf).natDegree + 2 ≤ (Conf.den (K := K) conf).natDegree + J

/-- The polynomial part of a decaying weight is `0` or has degree `≤ J − 2`. -/
theorem Conf.poly_eq_zero_or_natDegree_lt (conf : Conf) {J d : ℕ} (hdec : conf.Decaying (K := K) J d)
    {g : K[X]} (hg : g.natDegree ≤ d) : conf.poly g = 0 ∨ (conf.poly g).natDegree + 2 ≤ J := by
  by_cases hlt : (g * conf.num).natDegree < (Conf.den (K := K) conf).natDegree
  · left
    rw [Conf.poly_apply]
    exact (divByMonic_eq_zero_iff conf.den_monic).2 (degree_lt_degree hlt)
  · right
    rw [Conf.poly_apply, natDegree_divByMonic _ conf.den_monic]
    have h1 := natDegree_mul_le (p := g) (q := conf.num)
    unfold Conf.Decaying at hdec
    omega

/-- The kinds whose functional kills the polynomials of degree `≤ J − 2`: decaying, twisted and
`bernoulliTau` always; a moment kind exactly when `μ(t^e) = 0` for `e + 2 ≤ J` (the umbral moments do
not: `μ(1) = (J + 1)/12`, so an umbral polynomial part survives a decaying weight). -/
def InfKind.KillsLow : InfKind K → ℕ → Prop
  | .decaying, _ => True
  | .twisted _, _ => True
  | .moments μ, J => ∀ e, e + 2 ≤ J → μ e = 0
  | .bernoulliTau _, _ => True

/-- **Decaying ⇒ `ℒ_∞ = 0`**, consistently with the defined form: for a decaying weight, the `infForm` of
every kind that kills low degrees (`InfKind.KillsLow`: all but a general moment sequence) vanishes on test
functions of degree `≤ d`. -/
theorem infForm_eq_zero_of_decaying (kind : InfKind K) (J : ℕ) (hk : kind.KillsLow J) (k₀ : ℤ)
    (conf : Conf) {d : ℕ} (hdec : conf.Decaying (K := K) J d)
    {g : K[X]} (hg : g.natDegree ≤ d) : infForm kind J k₀ conf g = 0 := by
  rcases conf.poly_eq_zero_or_natDegree_lt hdec hg with h0 | hp
  · simp [infForm, h0]
  cases kind with
  | decaying => simp
  | twisted z => exact infForm_twisted_eq_zero z J k₀ conf (by omega)
  | moments μ =>
    simp only [infForm, LinearMap.comp_apply, InfKind.functional]
    rw [Lc_apply]
    refine Finset.sum_eq_zero fun e he => ?_
    have he' := Finset.mem_range.mp he
    rw [hk e (by omega), mul_zero]
  | bernoulliTau B => exact bernoulliTau_functional_of_degree_lt B J k₀ (by omega)

end

end CatalanCore.Uniform.Content.Generic.UR
