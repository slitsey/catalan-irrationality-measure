module

public import CatalanCore.Uniform.Content.Generic.UR.MinorRel
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# The local Laurent forms `ℒ_P`, the class forms `ℒ_C` and their Gram matrices (UR steps 1 and 3)

Schema (S1): a point `P` with uniformiser `u_P = t − a_P` carries the local Laurent form of order `o_P`,
jet order `J`: it reads the Taylor series of the test function `g` at `a_P` against the Laurent germ
`R(a_P + u) = u^{o_P} · U_P(u)` of the weight `R(t) = κ ∏_b (t − a_b)^{o_b}`.  The coefficient of the free
constant of index `s` is the coefficient `[u^{J − s}] (g R)(a_P + u)` times `(J − s)(J − s − 1) ⋯ (J − s − J + 1)`
(the integer `(J−s)^{\underline J}` of `D^J`), times the coefficient `c_P` of the point (twist `z^j`,
character `χ(j mod q)`).  Only the principal part contributes (`J − s < 0`), `m_P = max(0, −o_P)` coefficients.
So `κ_P` is not free data: it is the Laurent coefficient of the product `R`, determined by the positions and
orders of all the points (partial fractions).

* `Conf`: the points (integer positions, after scaling `t ↦ n q t` by a unit at `p`) and orders; `Conf.Ureg`
  the regular factor `U_a`; `readJetU` / `Conf.readJet` the form `ℒ_P` on germs; `classFormG` the class form
  `ℒ_C = Σ_{a ∈ C} ℒ_a` of a residue class mod `p`.
* `Germs`: a test function is given by its germ at every position; `polyGerms` the polynomial test
  functions.  `gramG` is the Gram matrix of a form on a pair-indexed family of test germs `Φ r s`
  (a product family `f_r · g_s` is the usual Gram; Hankel, linear, Cauchy, moment and Padé are instances).
* `Bd`: the integrality condition on a class disc: the Taylor coefficient `k` of a germ has valuation
  `≥ A − k`.  `Ureg_bd` proves it for the regular factor of a product weight in the bulk regime.
* `classGram_entry`: the class Gram matrix has entries `v ≥ N_C + 1 + w r s` (`N_C` the net order of the class).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open scoped Matrix

noncomputable section

/-! ### The integrality condition `Bd` -/

section Bd

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- A power series whose coefficient `k` has valuation `≥ A − k`. -/
def Bd (A : ℤ) (f : PowerSeries K) : Prop :=
  ∀ k : ℕ, ((A - k : ℤ) : WithTop ℤ) ≤ v (PowerSeries.coeff k f)

variable {v}

lemma Bd.mono {A A' : ℤ} {f : PowerSeries K} (h : Bd v A' f) (hA : A ≤ A') : Bd v A f := by
  intro k
  exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (h k)

lemma Bd.mul {A B : ℤ} {f g : PowerSeries K} (hf : Bd v A f) (hg : Bd v B g) :
    Bd v (A + B) (f * g) := by
  intro k
  rw [PowerSeries.coeff_mul]
  refine AddValuation.map_le_sum v fun x hx => ?_
  rw [AddValuation.map_mul]
  have hx' := Finset.mem_antidiagonal.mp hx
  refine le_trans (le_of_eq ?_) (add_le_add (hf x.1) (hg x.2))
  rw [← WithTop.coe_add]
  congr 1
  omega

lemma Bd.one : Bd v 0 (1 : PowerSeries K) := by
  intro k
  rw [PowerSeries.coeff_one]
  by_cases hk : k = 0
  · simp [hk, AddValuation.map_one]
  · simp [hk]

lemma Bd.pow {A : ℤ} {f : PowerSeries K} (hf : Bd v A f) (n : ℕ) : Bd v (n * A) (f ^ n) := by
  induction n with
  | zero => simpa using (Bd.one (v := v))
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hf
    convert this using 1
    push_cast
    ring

lemma Bd.prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries K) (A : ι → ℤ)
    (h : ∀ i ∈ s, Bd v (A i) (f i)) : Bd v (∑ i ∈ s, A i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bd.one (v := v))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `u + δ` is `Bd A` when `v δ ≥ A` and `A ≤ 1`. -/
lemma bd_lin {δ : K} {A : ℤ} (hA : A ≤ 1) (hδ : ((A : ℤ) : WithTop ℤ) ≤ v δ) :
    Bd v A (PowerSeries.X + PowerSeries.C δ) := by
  intro k
  rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
  by_cases h0 : k = 0
  · subst h0; simpa using hδ
  · by_cases h1 : k = 1
    · subst h1
      simp only [if_true, one_ne_zero, if_false, add_zero, AddValuation.map_one]
      exact WithTop.coe_le_coe.mpr (by omega)
    · simp [h0, h1]

/-- The valuation of an integer power of an element of valuation `s`. -/
lemma v_zpow_of {δ : K} {s : ℤ} (hδ : v δ = ((s : ℤ) : WithTop ℤ)) (z : ℤ) :
    v (δ ^ z) = ((s * z : ℤ) : WithTop ℤ) := by
  have hn : ∀ m : ℕ, v (δ ^ m) = ((s * (m : ℤ) : ℤ) : WithTop ℤ) := by
    intro m
    rw [AddValuation.map_pow, hδ, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_comm]
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast, AddValuation.map_inv, hn]
    simp

/-- The inverse series `(u + δ)^{-1} = Σ (-1)^r δ^{-(r+1)} u^r`. -/
def facSer (δ : K) : PowerSeries K :=
  PowerSeries.mk fun r => (-1 : K) ^ r * δ ^ (-((r : ℤ) + 1))

/-- `(u + δ)^o` as a power series in `u` (`δ ≠ 0` for `o < 0`). -/
def facPow (δ : K) (o : ℤ) : PowerSeries K :=
  if 0 ≤ o then (PowerSeries.X + PowerSeries.C δ) ^ o.toNat else (facSer δ) ^ (-o).toNat

lemma bd_ser {δ : K} {s : ℤ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hδ : v δ = ((s : ℤ) : WithTop ℤ)) :
    Bd v (-s) (facSer δ) := by
  intro k
  unfold facSer
  rw [PowerSeries.coeff_mk, AddValuation.map_mul, v_zpow_of hδ, AddValuation.map_pow,
    AddValuation.map_neg, AddValuation.map_one]
  simp only [smul_zero, zero_add]
  exact WithTop.coe_le_coe.mpr (by nlinarith)

/-- A factor `(u + δ)^o` with `v δ = 1` is `Bd o`. -/
lemma bd_facPow_one {δ : K} (hδ : v δ = 1) (o : ℤ) : Bd v o (facPow δ o) := by
  unfold facPow
  split_ifs with ho
  · have := (bd_lin (v := v) (δ := δ) (A := 1) le_rfl (by rw [hδ]; simp)).pow o.toNat
    convert this using 1
    omega
  · have hδ' : v δ = ((1 : ℤ) : WithTop ℤ) := by rw [hδ]; simp
    have := (bd_ser (v := v) (δ := δ) (s := 1) (by norm_num) le_rfl hδ').pow (-o).toNat
    convert this using 1
    omega

/-- A factor `(u + δ)^o` with `v δ = 0` is `Bd 0`. -/
lemma bd_facPow_zero {δ : K} (hδ : v δ = 0) (o : ℤ) : Bd v 0 (facPow δ o) := by
  unfold facPow
  split_ifs with ho
  · have := (bd_lin (v := v) (δ := δ) (A := 0) (by norm_num) (by rw [hδ]; simp)).pow o.toNat
    simpa using this
  · have hδ' : v δ = ((0 : ℤ) : WithTop ℤ) := by rw [hδ]; simp
    have := (bd_ser (v := v) (δ := δ) (s := 0) le_rfl (by norm_num) hδ').pow (-o).toNat
    simpa using this

end Bd

/-! ### Configurations: positions, orders, the regular factor -/

section Conf

variable {K : Type*} [Field K]

/-- The points of a weight `R(t) = ∏_{b ∈ pts} (t − b)^{ord b}`: integer positions (the positions of a
family scaled by `n q`, a unit at `p`) with their net orders. -/
structure Conf where
  pts : Finset ℤ
  ord : ℤ → ℤ
  /-- the window `N_a` of the point `a`: the number of integers strictly between `a` and the summation
  start `k₀` (`N_a = k₀ − 1 − a`; poles lie left of the start) -/
  win : ℤ → ℕ

namespace Conf

/-- The regular factor at `a`: `R(a + u) = u^{ord a} · U_a(u)`, `U_a = ∏_{b ≠ a} (u + (a − b))^{ord b}`. -/
def Ureg (conf : Conf) (a : ℤ) : PowerSeries K :=
  ∏ b ∈ conf.pts.erase a, facPow (((a - b : ℤ)) : K) (conf.ord b)

/-- The pole order `m_a = max(0, −ord a)`: the number of Laurent coefficients read at `a`. -/
def poleOrd (conf : Conf) (a : ℤ) : ℕ := (-(conf.ord a)).toNat

/-- The p-class of residue `ρ`: the points congruent to `ρ` modulo `p`. -/
def cls (conf : Conf) (p : ℕ) (ρ : ℤ) : Finset ℤ := conf.pts.filter fun b => b % (p : ℤ) = ρ % (p : ℤ)

/-- The net order of the class `ρ`. -/
def netC (conf : Conf) (p : ℕ) (ρ : ℤ) : ℤ := ∑ b ∈ conf.cls p ρ, conf.ord b

end Conf

/-- The integer `n (n−1) ⋯ (n − J + 1)` (the factor of `D^J` on `u^n`). -/
def fallInt (n : ℤ) (J : ℕ) : ℤ := ∏ i ∈ Finset.range J, (n - i)

/-- The rational part of a local form: the finite window sum `Σ_{i=1}^{N} c(a + i) · i^{-s}` over the integers
strictly between the point `a` and the summation start (for the twist `c(k) = z^k` this is `z^a H^{(s)}_N(z)`,
F1 (1.1)). -/
def hrat (c : ℤ → K) (a : ℤ) (N : ℕ) (s : ℕ) : K :=
  ∑ i ∈ Finset.Icc 1 N, c (a + (i : ℤ)) * ((i : ℤ) : K) ^ (-(s : ℤ))

/-- The coefficient of the Laurent coefficient `l = t + 1` of the local form at the point `a`, for a general
rational-part datum `ρ a s` (the window sum of F1 (1.1), or the convention (S) of the umbral rows):
`(−(1 + t))^{\underline J} · (Ω a s − ρ a s)`, `s = J + 1 + t`. -/
def jetWeightRat (J : ℕ) (Ω : ℤ → ℕ → K) (ρ : ℤ → ℕ → K) (a : ℤ) (t : ℕ) : K :=
  ((fallInt (-(1 + (t : ℤ))) J : ℤ) : K) * (Ω a (J + 1 + t) - ρ a (J + 1 + t))

/-- The coefficient of the Laurent coefficient `l = t + 1` of the local form at the point `a` (F1 (1.1)):
`(−(1 + t))^{\underline J} · (Ω a s − Σ_{i=1}^{N} c(a + i) i^{-s})`, `s = J + 1 + t`: the free constant
`Ω a s` attached to the pole (twist `c(k) = z^k`: `z^a X_s`) and, with it, the **rational part**
`−H^{(s)}_N` of the same Laurent coefficient. -/
def jetWeight (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (N : ℕ) (t : ℕ) : K :=
  ((fallInt (-(1 + (t : ℤ))) J : ℤ) : K) * (Ω a (J + 1 + t) - hrat c a N (J + 1 + t))

lemma jetWeight_eq_rat (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (N : ℕ) (t : ℕ) :
    jetWeight J Ω c a N t = jetWeightRat J Ω (fun a' s => hrat c a' N s) a t := rfl

/-- **The local Laurent form on germs.**  Reads the Taylor series `Γ` of the test function at the point:
`Σ_{t < m} wt t · [u^{m − 1 − t}] (Γ · U)`, i.e. the Laurent coefficients `n = −(1 + t)` of `Γ · u^{−m} U`. -/
def readJetU (m : ℕ) (wt : ℕ → K) (U : PowerSeries K) : PowerSeries K →ₗ[K] K :=
  ∑ t ∈ Finset.range m, wt t •
    ∑ x ∈ Finset.antidiagonal (m - 1 - t), PowerSeries.coeff x.2 U • PowerSeries.coeff x.1

lemma readJetU_apply (m : ℕ) (wt : ℕ → K) (U Γ : PowerSeries K) :
    readJetU m wt U Γ = ∑ t ∈ Finset.range m, wt t *
      ∑ x ∈ Finset.antidiagonal (m - 1 - t), PowerSeries.coeff x.2 U * PowerSeries.coeff x.1 Γ := by
  simp [readJetU, LinearMap.sum_apply]

/-- The local form `ℒ_a` of the point `a` with a general rational-part datum `ρ`. -/
def Conf.readJetRat (conf : Conf) (J : ℕ) (Ω ρ : ℤ → ℕ → K) (a : ℤ) : PowerSeries K →ₗ[K] K :=
  readJetU (conf.poleOrd a) (jetWeightRat J Ω ρ a) (conf.Ureg a)

/-- The local form `ℒ_a` of the point `a` of `conf`, jet order `J`, constants `Ω`, coefficients `c`. -/
def Conf.readJet (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) :
    PowerSeries K →ₗ[K] K :=
  readJetU (conf.poleOrd a) (jetWeight J Ω c a (conf.win a)) (conf.Ureg a)

lemma Conf.readJet_eq_rat (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) :
    conf.readJet J Ω c a = conf.readJetRat J Ω (fun a' s => hrat c a' (conf.win a') s) a := rfl

/-- A test function given by its germ (Taylor series) at every position. -/
abbrev Germs (K : Type*) [Field K] := ℤ → PowerSeries K

/-- The sum of local forms over a set of points. -/
def formG (s : Finset ℤ) (rd : ℤ → PowerSeries K →ₗ[K] K) : Germs K →ₗ[K] K :=
  ∑ a ∈ s, (rd a) ∘ₗ (LinearMap.proj a : Germs K →ₗ[K] PowerSeries K)

lemma formG_apply (s : Finset ℤ) (rd : ℤ → PowerSeries K →ₗ[K] K) (Γ : Germs K) :
    formG s rd Γ = ∑ a ∈ s, rd a (Γ a) := by
  simp [formG, LinearMap.sum_apply]

/-- The class form `ℒ_C`: the sum of the local forms of the points of the class `ρ mod p`. -/
def classFormG (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ) : Germs K →ₗ[K] K :=
  formG (conf.cls p ρ) (conf.readJet J Ω c)

/-- The full form `Σ_P ℒ_P` over all the points of `conf`. -/
def pointFormG (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) : Germs K →ₗ[K] K :=
  formG conf.pts (conf.readJet J Ω c)

/-- The class form with a general rational-part datum (convention (S) of the umbral rows). -/
def classFormGRat (conf : Conf) (J : ℕ) (Ω ρ : ℤ → ℕ → K) (p : ℕ) (r : ℤ) : Germs K →ₗ[K] K :=
  formG (conf.cls p r) (conf.readJetRat J Ω ρ)

/-- The full form with a general rational-part datum. -/
def pointFormGRat (conf : Conf) (J : ℕ) (Ω ρ : ℤ → ℕ → K) : Germs K →ₗ[K] K :=
  formG conf.pts (conf.readJetRat J Ω ρ)

/-- The Gram matrix of a form `L` on a pair-indexed family of test germs `Φ r s`
(`M_rs = ℒ(Φ_rs)`; a product family `Φ r s = f_r · g_s` is the Gram matrix of two test families). -/
def gramG (L : Germs K →ₗ[K] K) {h : ℕ} (Φ : Fin h → Fin h → Germs K) : Matrix (Fin h) (Fin h) K :=
  Matrix.of fun r s => L (Φ r s)

/-- The product family `Φ r s = f_r · g_s` of two test families of germs. -/
def prodFam {h : ℕ} (f g : Fin h → Germs K) : Fin h → Fin h → Germs K :=
  fun r s a => f r a * g s a

/-- The germ at `a` of a polynomial test function. -/
def jetGerm (a : K) : Polynomial K →ₗ[K] PowerSeries K where
  toFun g := PowerSeries.mk fun i => (Polynomial.taylor a g).coeff i
  map_add' g g' := by ext i; simp
  map_smul' c g := by ext i; simp

/-- Polynomial test functions as germs at the integer positions. -/
def polyGerms : Polynomial K →ₗ[K] Germs K :=
  LinearMap.pi fun a : ℤ => jetGerm (a : K)

end Conf

/-! ### The bulk regime and the valuation of a class form -/

section Val

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **The bulk regime of a class** (the papers' standing hypotheses on the integers): integers are
`v`-integral, integers congruent mod `p` differ by a multiple of `p` (`v ≥ 1`), the distinct points of the
class differ by exactly one power of `p` (`p² >` the span of the positions), points of different classes
differ by a `p`-unit. -/
structure Bulk (v : AddValuation K (WithTop ℤ)) (conf : Conf) (p : ℕ) (ρ : ℤ) : Prop where
  int : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)
  dvd : ∀ a b : ℤ, a % (p : ℤ) = b % (p : ℤ) → 1 ≤ v (((a - b : ℤ)) : K)
  same : ∀ a ∈ conf.cls p ρ, ∀ b ∈ conf.cls p ρ, b ≠ a → v (((a - b : ℤ)) : K) = 1
  other : ∀ a ∈ conf.cls p ρ, ∀ b ∈ conf.pts, b ∉ conf.cls p ρ → v (((a - b : ℤ)) : K) = 0
  win_ub : ∀ a ∈ conf.cls p ρ, ∀ i : ℕ, 1 ≤ i → i ≤ conf.win a → v (((i : ℤ)) : K) ≤ 1

lemma Conf.mem_cls {conf : Conf} {p : ℕ} {ρ a : ℤ} :
    a ∈ conf.cls p ρ ↔ a ∈ conf.pts ∧ a % (p : ℤ) = ρ % (p : ℤ) := by
  simp [Conf.cls]

/-- The regular factor of a product weight at a point of the class satisfies the integrality
condition `Bd` with the net order of the other points of the class. -/
lemma Ureg_bd {conf : Conf} {p : ℕ} {ρ : ℤ} (hB : Bulk v conf p ρ) {a : ℤ}
    (ha : a ∈ conf.cls p ρ) :
    Bd v (∑ b ∈ conf.pts.erase a, if b ∈ conf.cls p ρ then conf.ord b else 0) (conf.Ureg a) := by
  unfold Conf.Ureg
  refine Bd.prod _ _ _ fun b hb => ?_
  have hbpts : b ∈ conf.pts := Finset.mem_of_mem_erase hb
  by_cases hbc : b ∈ conf.cls p ρ
  · rw [if_pos hbc]
    exact bd_facPow_one (hB.same a ha b hbc (Finset.ne_of_mem_erase hb)) _
  · rw [if_neg hbc]
    exact bd_facPow_zero (hB.other a ha b hbpts hbc) _

lemma Na_add (conf : Conf) (p : ℕ) (ρ : ℤ) {a : ℤ} (ha : a ∈ conf.cls p ρ) :
    (∑ b ∈ conf.pts.erase a, if b ∈ conf.cls p ρ then conf.ord b else 0) + conf.ord a
      = conf.netC p ρ := by
  have hapts : a ∈ conf.pts := (Conf.mem_cls.mp ha).1
  unfold Conf.netC
  have hfilt : conf.pts.filter (fun b => b ∈ conf.cls p ρ) = conf.cls p ρ := by
    ext b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨(Conf.mem_cls.mp h).1, h⟩
  have h1 : ∑ b ∈ conf.cls p ρ, conf.ord b =
      ∑ b ∈ conf.pts, if b ∈ conf.cls p ρ then conf.ord b else 0 := by
    rw [← Finset.sum_filter, hfilt]
  rw [h1, ← Finset.add_sum_erase _ _ hapts, if_pos ha, add_comm]

/-- **The valuation of one local form.**  If the weights satisfy `v (wt t) ≥ −(B + t)`, `U` is `Bd Na` and
the germ `Γ` is `Bd W`, the reading of the first `m` Laurent coefficients has valuation
`≥ Na + W − m + 1 − B`. -/
theorem readJetU_val {m : ℕ} {wt : ℕ → K} {U Γ : PowerSeries K} {Na W B : ℤ}
    (hwt : ∀ t : ℕ, ((-(B + (t : ℤ)) : ℤ) : WithTop ℤ) ≤ v (wt t)) (hU : Bd v Na U)
    (hΓ : Bd v W Γ) :
    ((Na + W - m + 1 - B : ℤ) : WithTop ℤ) ≤ v (readJetU m wt U Γ) := by
  rw [readJetU_apply]
  refine AddValuation.map_le_sum v fun t ht => ?_
  rw [AddValuation.map_mul]
  have ht' := Finset.mem_range.mp ht
  have hin : ((Na + W - ((m - 1 - t : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      v (∑ x ∈ Finset.antidiagonal (m - 1 - t),
        PowerSeries.coeff x.2 U * PowerSeries.coeff x.1 Γ) := by
    refine AddValuation.map_le_sum v fun x hx => ?_
    rw [AddValuation.map_mul]
    have hx' := Finset.mem_antidiagonal.mp hx
    refine le_trans ?_ (add_le_add (hU x.2) (hΓ x.1))
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by omega)
  refine le_trans ?_ (add_le_add (hwt t) hin)
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr (by omega)

/-- `v (i^{-s}) ≥ −s` when `0 ≤ v i ≤ 1`. -/
lemma v_inv_pow_ge {i : K} (h0 : 0 ≤ v i) (h1 : v i ≤ 1) (s : ℕ) :
    ((-(s : ℤ) : ℤ) : WithTop ℤ) ≤ v (i ^ (-(s : ℤ))) := by
  have hne : v i ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hne
  have hq' : v i = ((q : ℤ) : WithTop ℤ) := hq.symm
  have hq0 : 0 ≤ q := by
    have := hq' ▸ h0
    exact_mod_cast this
  have hq1 : q ≤ 1 := by
    have := hq' ▸ h1
    exact_mod_cast this
  rw [v_zpow_of hq']
  exact WithTop.coe_le_coe.mpr (by nlinarith)

lemma hrat_ge {c : ℤ → K} (hc : ∀ k, 0 ≤ v (c k)) {a : ℤ} {N : ℕ}
    (hub : ∀ i : ℕ, 1 ≤ i → i ≤ N → v (((i : ℤ)) : K) ≤ 1)
    (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)) (s : ℕ) :
    ((-(s : ℤ) : ℤ) : WithTop ℤ) ≤ v (hrat c a N s) := by
  unfold hrat
  refine AddValuation.map_le_sum v fun i hi => ?_
  have hi' := Finset.mem_Icc.mp hi
  rw [AddValuation.map_mul]
  have h1 := v_inv_pow_ge (v := v) (hint i) (hub i hi'.1 hi'.2) s
  exact le_trans h1 (le_add_of_nonneg_left (hc _))

lemma jetWeightRat_ge {J : ℕ} {Ω ρ : ℤ → ℕ → K} (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) {a : ℤ}
    (hρ : ∀ s : ℕ, ((-(s : ℤ) : ℤ) : WithTop ℤ) ≤ v (ρ a s)) (t : ℕ) :
    ((-((J : ℤ) + 1 + t) : ℤ) : WithTop ℤ) ≤ v (jetWeightRat J Ω ρ a t) := by
  unfold jetWeightRat
  rw [AddValuation.map_mul]
  have hs : ((-((J : ℤ) + 1 + t) : ℤ) : WithTop ℤ) = ((-(((J + 1 + t : ℕ) : ℤ)) : ℤ) : WithTop ℤ) := by
    congr 1
  have h1 : ((-(((J + 1 + t : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ v (Ω a (J + 1 + t)) :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) (hΩ a _)
  have h2 := hρ (J + 1 + t)
  have h3 := AddValuation.map_sub v (Ω a (J + 1 + t)) (ρ a (J + 1 + t))
  rw [hs]
  exact le_trans (le_min h1 h2) (le_trans h3 (le_add_of_nonneg_left (hint _)))

lemma jetWeight_ge {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) {a : ℤ} {N : ℕ}
    (hub : ∀ i : ℕ, 1 ≤ i → i ≤ N → v (((i : ℤ)) : K) ≤ 1) (t : ℕ) :
    ((-((J : ℤ) + 1 + t) : ℤ) : WithTop ℤ) ≤ v (jetWeight J Ω c a N t) :=
  jetWeightRat_ge (J := J) (Ω := Ω) (ρ := fun a' s => hrat c a' N s) (a := a) hint hΩ
    (fun s => hrat_ge (v := v) hc hub hint s) t

/-- **Valuation of a class form, general rational part.**  If `ρ a s` has `v ≥ −s` at the points of the
class, then `v (ℒ_C Γ) ≥ N_C + W − J` on germs `Bd W`. -/
theorem classFormGRat_val {conf : Conf} {J : ℕ} {Ω ρ : ℤ → ℕ → K} {p : ℕ} {r : ℤ}
    (hB : Bulk v conf p r) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hρ : ∀ a ∈ conf.cls p r, ∀ s : ℕ, ((-(s : ℤ) : ℤ) : WithTop ℤ) ≤ v (ρ a s))
    {Γ : Germs K} {W : ℤ} (hΓ : ∀ a ∈ conf.cls p r, Bd v W (Γ a)) :
    ((conf.netC p r + W - J : ℤ) : WithTop ℤ) ≤ v (classFormGRat conf J Ω ρ p r Γ) := by
  unfold classFormGRat
  rw [formG_apply]
  refine AddValuation.map_le_sum v fun a ha => ?_
  unfold Conf.readJetRat
  by_cases hneg : conf.ord a < 0
  · have hm : (conf.poleOrd a : ℤ) = - conf.ord a := by unfold Conf.poleOrd; omega
    have := readJetU_val (wt := jetWeightRat J Ω ρ a) (m := conf.poleOrd a)
      (B := (J : ℤ) + 1)
      (fun t => by
        exact jetWeightRat_ge (v := v) (J := J) (Ω := Ω) (ρ := ρ) (a := a) hB.int hΩ (hρ a ha) t)
      (Ureg_bd hB ha) (hΓ a ha)
    have hNa := Na_add conf p r ha
    refine le_trans (WithTop.coe_le_coe.mpr ?_) this
    omega
  · have hm : conf.poleOrd a = 0 := by unfold Conf.poleOrd; omega
    rw [hm, readJetU_apply]
    simp [AddValuation.map_zero]

/-- **Valuation of a class form (the integrality of `ℒ_C`).**  On germs `Γ_a` that are `Bd W` at the
points of the class, `v (ℒ_C Γ) ≥ N_C + W − J`, `N_C` the net order of the class: the paper's level
`e = N_C − J` (F1 Theorem 3.1(1)); the rational part (the window sums with `p^{-s}` terms) is what makes
it sharp. -/
theorem classFormG_val {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    {Γ : Germs K} {W : ℤ} (hΓ : ∀ a ∈ conf.cls p ρ, Bd v W (Γ a)) :
    ((conf.netC p ρ + W - J : ℤ) : WithTop ℤ) ≤ v (classFormG conf J Ω c p ρ Γ) :=
  classFormGRat_val (ρ := fun a' s => hrat c a' (conf.win a') s) hB hΩ
    (fun a ha s => hrat_ge (v := v) hc (hB.win_ub a ha) hB.int s) hΓ

end Val

/-! ### The free constants `Ω a s` of the poles (spec C1) and the `p`-adic restriction of `v` -/

section Omega

variable {K : Type*} [Field K]

namespace Omega

/-- The twist form `Ω a s = c(a) · Λ_s` (the one-sided geometric sum; `c(k) = z^k`, `Λ_s = X_s`). -/
def twist (c : ℤ → K) (Λ : ℕ → K) : ℤ → ℕ → K := fun a s => c a * Λ s

/-- Covariant constants: `Ω(a, s) = z^a · X_{s, ⟨a⟩}` with `⟨a⟩ = a mod q` the residue modulo the
coefficient period (cosets, characters). -/
def cov (z : K) (q : ℕ) (X : ℤ → ℕ → K) : ℤ → ℕ → K := fun a s => z ^ a * X (a % (q : ℤ)) s

/-- Multicoset / character constants `Ω(a, s) = Σ_γ κ_γ(a mod q, s) · X_γ`. -/
def multi {ι : Type*} (q : ℕ) (G : Finset ι) (κ : ι → ℤ → ℕ → K) (X : ι → K) : ℤ → ℕ → K :=
  fun a s => ∑ γ ∈ G, κ γ (a % (q : ℤ)) s * X γ

lemma cov_shift {z : K} (hz : z ≠ 0) {q : ℕ} (X : ℤ → ℕ → K) {a b : ℤ}
    (h : a % (q : ℤ) = b % (q : ℤ)) (s : ℕ) :
    cov z q X a s = z ^ (a - b) * cov z q X b s := by
  unfold cov
  rw [h, zpow_sub₀ hz]
  field_simp

lemma multi_periodic {ι : Type*} (q : ℕ) (G : Finset ι) (κ : ι → ℤ → ℕ → K) (X : ι → K) {a b : ℤ}
    (h : a % (q : ℤ) = b % (q : ℤ)) (s : ℕ) : multi q G κ X a s = multi q G κ X b s := by
  unfold multi
  rw [h]

variable {v : AddValuation K (WithTop ℤ)}

lemma twist_nonneg {c : ℤ → K} {Λ : ℕ → K} (hc : ∀ k, 0 ≤ v (c k)) (hΛ : ∀ s, 0 ≤ v (Λ s)) :
    ∀ a s, 0 ≤ v (twist c Λ a s) := fun a s => by
  unfold twist
  rw [AddValuation.map_mul]
  exact add_nonneg (hc a) (hΛ s)

lemma cov_nonneg {z : K} (hz : v z = 0) {q : ℕ} {X : ℤ → ℕ → K}
    (hX : ∀ r s, 0 ≤ v (X r s)) : ∀ a s, 0 ≤ v (cov z q X a s) := fun a s => by
  unfold cov
  rw [AddValuation.map_mul, v_zpow_of (s := 0) (by simpa using hz)]
  simpa using hX _ s

lemma multi_nonneg {ι : Type*} {q : ℕ} {G : Finset ι} {κ : ι → ℤ → ℕ → K} {X : ι → K}
    (hκ : ∀ γ r s, 0 ≤ v (κ γ r s)) (hX : ∀ γ, 0 ≤ v (X γ)) :
    ∀ a s, 0 ≤ v (multi q G κ X a s) := fun a s => by
  unfold multi
  refine AddValuation.map_le_sum v fun γ _ => ?_
  rw [AddValuation.map_mul]
  exact le_trans (by simp) (add_nonneg (hκ γ _ s) (hX γ))

end Omega

/-- **`v` restricted to `ℤ` is `v_p`.**  Integers are `v`-integral, integers `1 ≤ i < p` are `v`-units. -/
structure PAdicVal (v : AddValuation K (WithTop ℤ)) (p : ℕ) : Prop where
  nat : ∀ n : ℕ, 0 < n → v (n : K) = ((multiplicity p n : ℕ) : WithTop ℤ)

lemma v_nat_eq_zero_of_lt {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hv : PAdicVal v p) {i : ℕ}
    (h0 : 0 < i) (hi : i < p) : v (i : K) = 0 := by
  have h1 : multiplicity p i = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega))
  rw [hv.nat i h0, h1]
  rfl

lemma PAdicVal.nat_nonneg {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hv : PAdicVal v p) (n : ℕ) :
    0 ≤ v (n : K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [AddValuation.map_zero]
  · rw [hv.nat n hn]
    exact_mod_cast Nat.zero_le _

lemma PAdicVal.int_nonneg {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hv : PAdicVal v p) (n : ℤ) :
    0 ≤ v ((n : ℤ) : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hv.nat_nonneg m
  · rw [Int.cast_neg, AddValuation.map_neg]
    simpa using hv.nat_nonneg m

end Omega


/-! ### Forms on polynomials, Gram matrices, the Hankel and linear pairings -/

section Pairings

variable {K : Type*} [Field K]

/-- A form on polynomial test functions. -/
abbrev PolyForm (K : Type*) [Field K] := Polynomial K →ₗ[K] K

/-- The form on polynomials of a form on germs: `g ↦ ℒ (germs of g)`. -/
def PolyForm.ofGerms (L : Germs K →ₗ[K] K) : PolyForm K := L ∘ₗ polyGerms

/-- The class form on polynomial test functions. -/
def classForm (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ) : PolyForm K :=
  PolyForm.ofGerms (classFormG conf J Ω c p ρ)

/-- The **Gram matrix** of a form on two polynomial test families: `M_rs = ℒ (f_r · g_s)`. -/
def gram (L : PolyForm K) {h : ℕ} (u w : Fin h → Polynomial K) : Matrix (Fin h) (Fin h) K :=
  Matrix.of fun r s => L (u r * w s)

/-- The Hankel pairing: `H_rs = ℒ (X^{r+s})` on the test space of size `h` (test families `X^r`). -/
def hankelMat (L : PolyForm K) (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  Matrix.of fun r s => L (Polynomial.X ^ ((r : ℕ) + (s : ℕ)))

/-- The linear pairing (`H = 1`): the row `ℒ (X^c)`, one linear form against the test basis. -/
def linearRow (L : PolyForm K) (h : ℕ) : Matrix (Fin 1) (Fin h) K :=
  Matrix.of fun _ c => L (Polynomial.X ^ (c : ℕ))

lemma gram_X_pow (L : PolyForm K) (h : ℕ) :
    gram L (fun r : Fin h => (Polynomial.X : Polynomial K) ^ (r : ℕ))
      (fun s : Fin h => (Polynomial.X : Polynomial K) ^ (s : ℕ)) = hankelMat L h := by
  ext r s
  simp [gram, hankelMat, pow_add]

/-- The monomial germ family `Φ_rs = (X^{r+s})` (the Hankel pairing on germs). -/
def monoFam (K : Type*) [Field K] (h : ℕ) : Fin h → Fin h → Germs K :=
  fun r s => polyGerms (Polynomial.X ^ ((r : ℕ) + (s : ℕ)))

/-- The germ family of the basis `(X − β)^i` (the basis in which a class form is integral). -/
def shiftFam (β : K) (h : ℕ) : Fin h → Fin h → Germs K :=
  fun r s => polyGerms ((Polynomial.X - Polynomial.C β) ^ ((r : ℕ) + (s : ℕ)))

lemma gramG_monoFam (L : Germs K →ₗ[K] K) (h : ℕ) :
    gramG L (monoFam K h) = hankelMat (PolyForm.ofGerms L) h := rfl

/-- The unitriangular change of basis `X^r = Σ_k C(r,k) β^{r−k} (X − β)^k`. -/
def Umat (β : K) (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  Matrix.of fun r k => ((r : ℕ).choose k : K) * β ^ ((r : ℕ) - (k : ℕ))

lemma poly_expand (β : K) {h r : ℕ} (hr : r < h) :
    (Polynomial.X : Polynomial K) ^ r =
      ∑ k : Fin h, Umat β h ⟨r, hr⟩ k • (Polynomial.X - Polynomial.C β) ^ (k : ℕ) := by
  have h1 : (Polynomial.X : Polynomial K) = (Polynomial.X - Polynomial.C β) + Polynomial.C β := by
    ring
  have h2 : ∑ k : Fin h, Umat β h ⟨r, hr⟩ k • (Polynomial.X - Polynomial.C β) ^ (k : ℕ) =
      ∑ k ∈ Finset.range h, ((r.choose k : K) * β ^ (r - k)) • (Polynomial.X - Polynomial.C β) ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => ((r.choose k : K) * β ^ (r - k)) •
      (Polynomial.X - Polynomial.C β) ^ k) h
  rw [h2]
  have hsub : Finset.range (r + 1) ⊆ Finset.range h := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · conv_lhs => rw [h1, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.smul_eq_C_mul]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · intro m _ hm
    have : r < m := by simpa using hm
    simp [Nat.choose_eq_zero_of_lt this]

lemma gram_mono (L : Germs K →ₗ[K] K) (β : K) (h : ℕ) :
    gramG L (monoFam K h) = Umat β h * gramG L (shiftFam β h) * (Umat β h)ᵀ := by
  ext r s
  have key : (Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)) =
      ∑ k : Fin h, ∑ l : Fin h, (Umat β h r k * Umat β h s l) •
        (Polynomial.X - Polynomial.C β) ^ ((k : ℕ) + (l : ℕ)) := by
    rw [pow_add]
    conv_lhs => rw [poly_expand β r.2, poly_expand β s.2]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, ← pow_add]
  simp only [gramG, monoFam, shiftFam, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [key]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma v_pow_ge {v : AddValuation K (WithTop ℤ)} {x : K} (hx : ((1 : ℤ) : WithTop ℤ) ≤ v x) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ v (x ^ n) := by
  induction n with
  | zero => simp [AddValuation.map_one]
  | succ n ih =>
    rw [pow_succ, AddValuation.map_mul]
    push_cast
    exact add_le_add ih hx

lemma Umat_nonneg {v : AddValuation K (WithTop ℤ)} (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)) {β : K}
    (hβ : 0 ≤ v β) (h : ℕ) (r k : Fin h) : 0 ≤ v (Umat β h r k) := by
  unfold Umat
  simp only [Matrix.of_apply]
  rw [AddValuation.map_mul, AddValuation.map_pow]
  refine add_nonneg ?_ (nsmul_nonneg hβ _)
  have := hint (((r : ℕ).choose k : ℕ) : ℤ)
  simpa using this

/-- The germ of a shifted power at a point of the class is `Bd` (the points of the class reduce to
the one point `β` modulo `p`). -/
lemma jetGerm_pow_bd {v : AddValuation K (WithTop ℤ)} {a β : K} (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K))
    (hδ : ((1 : ℤ) : WithTop ℤ) ≤ v (a - β)) (m : ℕ) :
    Bd v m (jetGerm a ((Polynomial.X - Polynomial.C β) ^ m)) := by
  intro k
  have htay : Polynomial.taylor a ((Polynomial.X - Polynomial.C β) ^ m) =
      (Polynomial.X + Polynomial.C (a - β)) ^ m := by
    rw [Polynomial.taylor_pow, map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
    congr 1
    rw [Polynomial.C_sub]
    ring
  show _ ≤ v (PowerSeries.coeff k (PowerSeries.mk fun i =>
    (Polynomial.taylor a ((Polynomial.X - Polynomial.C β) ^ m)).coeff i))
  rw [PowerSeries.coeff_mk, htay, Polynomial.coeff_X_add_C_pow]
  by_cases hk : k ≤ m
  · rw [AddValuation.map_mul]
    have h1 := v_pow_ge hδ (m - k)
    have h2 : 0 ≤ v (((m.choose k : ℕ) : K)) := by
      have := hint ((m.choose k : ℕ) : ℤ)
      simpa using this
    have h3 : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := by omega
    refine le_trans ?_ (le_trans h1 (le_add_of_nonneg_right h2))
    rw [h3]
  · have : m < k := by omega
    simp [Nat.choose_eq_zero_of_lt this, AddValuation.map_zero]

lemma det_zero_of_card_lt {v : AddValuation K (WithTop ℤ)} {h j : ℕ} (hj : h < j)
    (H : Matrix (Fin h) (Fin h) K) (f g : Fin j → Fin h) : (H.submatrix f g).det = 0 := by
  have hf : ¬ Function.Injective f := by
    intro hinj
    have := Fintype.card_le_of_injective f hinj
    simp at this
    omega
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, i', hii, hne⟩ := hf
  exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [hii])

end Pairings

/-! ### The rung relation of a class Hankel matrix (row L1's core) -/

section HankelRel

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **The class Hankel matrix satisfies the rung relation with the L1 rungs.**  In the bulk regime of the
class `ρ mod p`, with integral constants `Ω` and coefficients `c`, the Hankel matrix of the class form
`ℒ_C` on the monomials has every `j × j` minor of valuation `≥ Σ_{i<j} (N_C − J + 2 i)`: the sum of the
`j` smallest rungs `e + 2i`, `e = N_C − J` (net order minus jet order). -/
theorem classHankel_minorRel {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    {β : ℤ} (hβ : β % (p : ℤ) = ρ % (p : ℤ)) (h : ℕ) :
    MinorRel v (fun i : Fin h => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ) (monoFam K h)) := by
  have hshift : ∀ r s : Fin h,
      (((conf.netC p ρ - J) + (r : ℕ) + (s : ℕ) : ℤ) : WithTop ℤ) ≤
        v (gramG (classFormG conf J Ω c p ρ) (shiftFam (β : K) h) r s) := by
    intro r s
    have hbd : ∀ a ∈ conf.cls p ρ, Bd v (((r : ℕ) + (s : ℕ) : ℕ) : ℤ)
        (shiftFam (β : K) h r s a) := by
      intro a ha
      have hdvd := hB.dvd a β (by rw [(Conf.mem_cls.mp ha).2, hβ])
      rw [Int.cast_sub] at hdvd
      exact jetGerm_pow_bd hB.int (by simpa using hdvd) _
    have := classFormG_val (J := J) hB hΩ hc hbd
    refine le_trans (WithTop.coe_le_coe.mpr ?_) this
    push_cast
    omega
  have hrel : MinorRel v (fun i : Fin h => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ) (shiftFam (β : K) h)) :=
    MinorRel.lin_of_entries (m := h) _ _ hshift
      (fun j hj f g => det_zero_of_card_lt (v := v) hj _ f g)
  rw [gram_mono _ (β : K)]
  have hβint : 0 ≤ v (β : K) := hB.int β
  exact MinorRelOn.mul_integral (Umat_nonneg hB.int hβint h) (fun r s => by
    rw [Matrix.transpose_apply]; exact Umat_nonneg hB.int hβint h s r) hrel

end HankelRel

end

end CatalanCore.Uniform.Content.Generic.UR
