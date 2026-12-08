module

public import CatalanCore.Uniform.Content.Generic.HOL.Reflect
public import Mathlib.NumberTheory.Bernoulli

@[expose] public section

/-!
# The umbral construction D(8) and its rational part `ρ` (spec §1.2 "Umbral", FLAG U1; ledger entry C07)

An umbral construction (ζ(5), ζ(7), Lai) is a functional on rational functions given by

* its **pole constants**: for every pole `a` and Laurent coefficient `l ≥ 1`, the value `w a l` of the
  functional on the principal part `(t − a)^{-l}` (free constant `Ω a s` minus a rational part, times the
  jet factor and the exact unit scalar): the construction's own partial-fraction data;
* its **polynomial part**: the Bernoulli moments `B` (`L(x^d) = B_d`), `P ↦ L(D^{J−1}P)`.

`UmbralData.rho` is the rational part **derived** from the construction's own weights `w`: it is the unique
`ρ` with `jetWeightRat J Ω ρ a t = w a (t+1)`, i.e. `ρ a s = Ω a s − w a (s − J) / fall(−(s − J), J)`
(`derivedRho`, `jetWeightRat_derived`).  No convention enters: whichever table `w` the dictionary supplies,
the theorem `UmbralData.form_eq_of_weights` states the construction's value as the core's
`pointFormGRat conf J Ω ρ` on the germs plus `ℒ_∞`.  The three conventions of the record are then
*statements about `w`*, checked by the umbral wave's truth check (see NOTES).
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

theorem fallInt_neg_cast_ne_zero [CharZero K] (l J : ℕ) (hl : 1 ≤ l) :
    ((fallInt (-(l : ℤ)) J : ℤ) : K) ≠ 0 := by
  rw [fallInt_neg]
  have h : (J.factorial * (l + J - 1).choose J) ≠ 0 :=
    Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne'
  push_cast
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  exact_mod_cast h

/-- **The derived rational part**: `ρ a s := Ω a s − w a (s − J) / fall(−(s − J), J)`. -/
def derivedRho (J : ℕ) (Ω : ℤ → ℕ → K) (w : ℤ → ℕ → K) : ℤ → ℕ → K :=
  fun a s => Ω a s - w a (s - J) / ((fallInt (-((s - J : ℕ) : ℤ)) J : ℤ) : K)

/-- `jetWeightRat` with the derived `ρ` reproduces the weights `w` (Laurent coefficient `l = t + 1`). -/
theorem jetWeightRat_derived [CharZero K] (J : ℕ) (Ω : ℤ → ℕ → K) (w : ℤ → ℕ → K) (a : ℤ) (t : ℕ) :
    jetWeightRat J Ω (derivedRho J Ω w) a t = w a (t + 1) := by
  unfold jetWeightRat derivedRho
  have e : J + 1 + t - J = t + 1 := by omega
  have e2 : (-(1 + (t : ℤ))) = -((t + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, e2]
  have hne := fallInt_neg_cast_ne_zero (K := K) (t + 1) J (by omega)
  field_simp
  ring

/-- The data of an umbral construction: points and orders, jet order `J`, start `k₀`, the free constants
`Ω a s` per pole, the weights `w a l` of the principal parts, and the Bernoulli moments of the
polynomial part. -/
structure UmbralData (K : Type*) [Field K] where
  conf : Conf
  J : ℕ
  k0 : ℤ
  Ω : ℤ → ℕ → K
  w : ℤ → ℕ → K
  B : ℕ → K

/-- The construction of an umbral description: the pole part with the weights `w`, and the polynomial part
`P ↦ L(D^{J−1} P)` with the Bernoulli moments `B` (the core's `InfKind.bernoulliTau`; the umbral polynomial
part of the umbral kernel is the moment kind, `UmbralKernel.construction`). -/
def UmbralData.construction (U : UmbralData K) : Construction K where
  pts := U.conf.pts
  ord := U.conf.ord
  w := U.w
  Lc := (InfKind.bernoulliTau U.B).functional U.J U.k0

/-- **The rational part of the umbral construction, derived from its own weights.** -/
def UmbralData.rho (U : UmbralData K) : ℤ → ℕ → K := derivedRho U.J U.Ω U.w

/-- **Lemma HOL(a), umbral kind (D(8)), spec §1.4**: the construction's value is the core's local form with
the derived rational part `ρ` on the germs of `g`, plus the umbral `ℒ_∞ = Λ_c ∘ Poly`. -/
theorem UmbralData.form_eq_of_weights [CharZero K] (U : UmbralData K) (g : K[X]) :
    U.construction.form g =
      PolyForm.ofGerms (pointFormGRat U.conf U.J U.Ω U.rho) g +
        infForm (.bernoulliTau U.B) U.J U.k0 U.conf g := by
  rw [Construction.form_eq, pointPart_eq_readJet _ U.conf.win g]
  have hpoly : U.construction.Lc (polyPart (algebraMap K[X] (RatFunc K) g *
      wtRF K U.construction.pts U.construction.ord)) = infForm (.bernoulliTau U.B) U.J U.k0 U.conf g := by
    exact congrArg ((InfKind.bernoulliTau U.B).functional U.J U.k0) (polyPart_eq_poly U.conf g)
  rw [hpoly]
  congr 1
  unfold PolyForm.ofGerms pointFormGRat
  simp only [LinearMap.comp_apply, formG_apply, polyGerms, LinearMap.pi_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  show readJetU (poleOrdC U.conf.ord a) (fun t => U.w a (t + 1)) (Conf.Ureg U.conf a) (jetGerm (a : K) g) = _
  simp only [Conf.readJetRat, Conf.poleOrd, poleOrdC, UmbralData.rho]
  congr 2
  funext t
  exact (jetWeightRat_derived U.J U.Ω U.w a t).symm

/-- **Generic form equality for a construction whose weights are `jetWeightRat`** (any `Lc`). -/
theorem Construction.form_eq_rat [CharZero K] (C : Construction K) (J : ℕ) (Ω ρ : ℤ → ℕ → K) (win : ℤ → ℕ)
    (hw : ∀ a t, C.w a (t + 1) = jetWeightRat J Ω ρ a t) (g : K[X]) :
    C.form g = PolyForm.ofGerms (pointFormGRat (⟨C.pts, C.ord, win⟩ : Conf) J Ω ρ) g +
      C.Lc ((⟨C.pts, C.ord, win⟩ : Conf).poly g) := by
  rw [Construction.form_eq, pointPart_eq_readJet _ win g, polyPart_eq_poly (⟨C.pts, C.ord, win⟩ : Conf) g]
  congr 1
  unfold PolyForm.ofGerms pointFormGRat
  simp only [LinearMap.comp_apply, formG_apply, polyGerms, LinearMap.pi_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  show readJetU (poleOrdC C.ord a) (fun t => C.w a (t + 1)) (Conf.Ureg (⟨C.pts, C.ord, win⟩ : Conf) a)
    (jetGerm (a : K) g) = _
  simp only [Conf.readJetRat, Conf.poleOrd, poleOrdC]
  congr 2
  funext t
  exact hw a t

/-! ### The umbral kernel `D_N^r / D_K`, defined from the functional (truth.py, KERNEL-R §8)

The functional `μ` (convention (S)) on `K[t]` extended to the principal parts at `t = −j²`:
`μ(t^e) = (−1)^e B_{2e+2} ∏_{k=3}^{J+1} (2e + k) / J!`,
`μ(1/(t + j²)) = j^J (X − H_j^{(J+1)}) + 1/(2j) − 1/J`.
The Gram entries are `μ(D_N(t)^r t^m / D_K(t))`, `D_m(t) = ∏_{j ≤ m} (t + j²)`. -/

/-- `j = √(−a)` for `a = −j²`. -/
def jOf (a : ℤ) : ℕ := Nat.sqrt (-a).toNat

/-- `H_j^{(J+1)} = Σ_{i=1}^{j} i^{-(J+1)}`. -/
def harmUm (K : Type*) [Field K] (J j : ℕ) : K := ∑ i ∈ Finset.Icc 1 j, ((i : K) ^ (J + 1))⁻¹

/-- The umbral moments `μ(t^e)` of the polynomial part. -/
def umbralMoment (K : Type*) [Field K] (J e : ℕ) : K :=
  (-1) ^ e * ((bernoulli (2 * e + 2) : ℚ) : K) * (∏ k ∈ Finset.Icc 3 (J + 1), ((2 * e + k : ℕ) : K)) /
    (J.factorial : K)

/-- The pole constant `μ(1/(t + j²))` (convention (S)), `X` the free constant `ζ(J+1)`. -/
def umbralPole (J : ℕ) (X : K) (j : ℕ) : K :=
  (j : K) ^ J * (X - harmUm K J j) + 1 / (2 * (j : K)) - 1 / (J : K)

/-- The umbral kernel `D_N^r / D_K`, jet order `J`. -/
structure UmbralKernel (K : Type*) [Field K] where
  J : ℕ
  r : ℕ
  N : ℕ
  K' : ℕ
  X : K

/-- The configuration of `D_N^r/D_K` in the spine `t`: points `−j²`, `j ≤ K'`, order `r − 1` for `j ≤ N`
(zeros), `−1` for `N < j ≤ K'` (simple poles). -/
def UmbralKernel.conf (U : UmbralKernel K) : Conf where
  pts := (Finset.Icc 1 U.K').image (fun j : ℕ => -((j : ℤ) ^ 2))
  ord a := if jOf a ≤ U.N then (U.r : ℤ) - 1 else -1
  win _ := 0

/-- **The umbral construction**, defined from the functional: weight of the principal part at `t = −j²`
(`l = 1`) is `μ(1/(t+j²))`, the polynomial part is `Lc` of the moments `μ(t^e)`. -/
def UmbralKernel.construction (U : UmbralKernel K) : Construction K where
  pts := U.conf.pts
  ord := U.conf.ord
  w a l := if l = 1 then umbralPole U.J U.X (jOf a) else 0
  Lc := Lc (umbralMoment K U.J)

/-- The free constants `Ω(−j², s) = (−1)^J j^J X / J!` (the `X`-part of the weight). -/
def UmbralKernel.Omega (U : UmbralKernel K) : ℤ → ℕ → K :=
  fun a _ => (-1) ^ U.J * ((jOf a : ℕ) : K) ^ U.J * U.X / (U.J.factorial : K)

/-- The weights as a table (`l = 1` only). -/
def UmbralKernel.wt (U : UmbralKernel K) : ℤ → ℕ → K := fun a l => if l = 1 then umbralPole U.J U.X (jOf a) else 0

/-- The derived rational part. -/
def UmbralKernel.rho (U : UmbralKernel K) : ℤ → ℕ → K := derivedRho U.J U.Omega U.wt

/-- **The weights are `jetWeightRat J Ω ρ` with the derived `ρ`.**  (At a simple pole `t = 0`, `l = 1`; a
double pole would read `w a (t+1)` for `t ≥ 1`, which the table gives `0` for: the kernel has simple
poles only.) -/
theorem UmbralKernel.weights [CharZero K] (U : UmbralKernel K) (a : ℤ) (t : ℕ) :
    U.construction.w a (t + 1) = jetWeightRat U.J U.Omega U.rho a t := by
  have := jetWeightRat_derived U.J U.Omega U.wt a t
  exact this.symm

/-- **Lemma HOL(a), umbral kind (D(8)): correctness.**  The construction defined from the functional `μ`
(convention (S)) has the value `ℒ_𝒫 ∘ polyGerms + ℒ_∞` with the core's `pointFormGRat` (rational part `ρ`
derived below) and `ℒ_∞ = Lc(μ) ∘ Conf.poly`. -/
theorem UmbralKernel.form_correct [CharZero K] (U : UmbralKernel K) (g : K[X]) :
    U.construction.form g =
      PolyForm.ofGerms (pointFormGRat U.conf U.J U.Omega U.rho) g +
        (Lc (umbralMoment K U.J)) (U.conf.poly g) :=
  Construction.form_eq_rat U.construction U.J U.Omega U.rho (fun _ => 0) (U.weights) g

/-- **Bridge to the core's `ℒ_∞`**: the umbral polynomial part `Lc (umbralMoment K J) ∘ Conf.poly` is
`infForm` of the moment kind (`UR.InfKind.moments`), for any start. -/
theorem infForm_moments_umbralMoment (J : ℕ) (k₀ : ℤ) (conf : Conf) :
    infForm (.moments (umbralMoment K J)) J k₀ conf = (Lc (umbralMoment K J)) ∘ₗ conf.poly := rfl

/-- **`UmbralKernel.form_correct`, read through `infForm`** (the umbral `ℒ_∞` of the core, kind `moments`). -/
theorem UmbralKernel.form_correct_infForm [CharZero K] (U : UmbralKernel K) (k₀ : ℤ) (g : K[X]) :
    U.construction.form g =
      PolyForm.ofGerms (pointFormGRat U.conf U.J U.Omega U.rho) g +
        infForm (.moments (umbralMoment K U.J)) U.J k₀ U.conf g :=
  U.form_correct g

/-- **The derived rational part, explicitly**, at the pole `t = −j²`, constant index `s = J + 1`:
`ρ = (−1)^J (j^J H_j^{(J+1)} − 1/(2j) + 1/J) / J!`.  (Convention (S) of truth.py; checked in exact
rationals against `truth.py` for `(J, r, K, N) = (4, 6, 4, 2), (4, 6, 5, 2), (4, 6, 6, 3)`.) -/
theorem UmbralKernel.rho_explicit [CharZero K] (U : UmbralKernel K) (a : ℤ) (hJ : 0 < U.J) :
    U.rho a (U.J + 1) = (-1) ^ U.J *
      (((jOf a : ℕ) : K) ^ U.J * harmUm K U.J (jOf a) - 1 / (2 * ((jOf a : ℕ) : K)) + 1 / (U.J : K)) /
        (U.J.factorial : K) := by
  unfold UmbralKernel.rho derivedRho UmbralKernel.Omega UmbralKernel.wt umbralPole
  have e : U.J + 1 - U.J = 1 := by omega
  have hf : ((fallInt (-((1 : ℕ) : ℤ)) U.J : ℤ) : K) = (-1) ^ U.J * (U.J.factorial : K) := by
    rw [show (-((1 : ℕ) : ℤ)) = -(1 : ℕ) by rfl, fallInt_neg]
    push_cast
    simp
  rw [e, if_pos rfl, hf]
  have hJ' : (U.J.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  have hsq : ((-1 : K) ^ U.J) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hsq]
  ring

end

end CatalanCore.Uniform.Content.Generic.HOL
