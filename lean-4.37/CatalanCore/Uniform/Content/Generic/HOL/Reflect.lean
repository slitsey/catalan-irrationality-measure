module

public import CatalanCore.Uniform.Content.Generic.HOL.NodeCorrect
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFormRefl

@[expose] public section

/-!
# Reflected families and the FLSZ mirror sum (spec §1.2 "Reflection", A5, A6; ledger entry C07)

* **Reflected families** (Liu): the construction is the one-sided node-family construction in the variable
  `x` on the configuration `Conf.ofFamilyRefl` (points `±j`, symmetric orders, centre order), so
  `NodeData.form_correct` applies verbatim (`form_correct_refl`).
* **The FLSZ mirror sum**: `Σ_{x ≥ k₀} + ε Σ_{x ≤ −k₀}`.  `reflectGerm_polyGerms` validates the core's
  `reflectGerm` (`reflectGerm (polyGerms g) = polyGerms (g(−x))`), and `mirror_correct` equates the
  construction of `conf` plus `ε` times the construction of `conf.mirror` on `g(−x)` with the core's
  `mirrorFormG` plus the two polynomial parts.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

theorem coeff_comp_neg_X (q : K[X]) (i : ℕ) : (q.comp (-X)).coeff i = (-1) ^ i * q.coeff i := by
  induction q using Polynomial.induction_on' generalizing i with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    have h1 : (monomial n a).comp (-X : K[X]) = C (a * (-1) ^ n) * X ^ n := by
      rw [Polynomial.monomial_comp, neg_pow]
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [h1, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : i = n
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

theorem taylor_comp_neg_X (a : K) (g : K[X]) :
    taylor a (g.comp (-X)) = (taylor (-a) g).comp (-X) := by
  have : ((taylorAlgHom a).comp (Polynomial.aeval (-X : K[X]))) =
      ((Polynomial.aeval (-X : K[X])).comp (taylorAlgHom (-a))) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.coe_taylorAlgHom, map_neg,
      Polynomial.taylor_X, Polynomial.neg_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.C_neg]
    simp [Polynomial.taylor_C]
    ring
  have h := congrArg (fun φ => φ g) this
  simpa [Polynomial.comp_eq_aeval] using h

/-- **`reflectGerm` validated**: the germ of `g(−x)` at `a` is the reflected germ of `g` at `−a`. -/
theorem reflectGerm_polyGerms (g : K[X]) :
    reflectGerm (polyGerms g) = polyGerms (g.comp (-X)) := by
  funext a
  ext i
  simp only [reflectGerm, polyGerms, jetGerm, flipSeries, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.pi_apply, PowerSeries.coeff_mk]
  rw [taylor_comp_neg_X, coeff_comp_neg_X]
  push_cast
  rfl

/-! ### Node families and reflected families -/

/-- The node data of a family `F` at scale `n` (pure jet `D^{F.J}`, Lean normalisation: scalar `J!`),
twist/character coefficients `F.coefZ n K`, start `F.k0 n`, constants `Ω`. -/
def NodeData.ofFamily (F : NodeFamily) (n : ℕ) (K : Type*) [Field K] (Ω : ℤ → ℕ → K) : NodeData K :=
  NodeData.single (F.coefZ n K) Ω (F.k0 n) F.J

/-- **Lemma HOL(a) for node families** (spec §1.4): the construction of the family on `Conf.ofFamily`
(poles at `a = −j`, window `k₀ − 1 − a`, `k₀ = ⌊nA₀⌋ + 1`) is `ℒ_𝒫 ∘ polyGerms + ℒ_∞`. -/
theorem form_correct_ofFamily [CharZero K] (F : NodeFamily) (n : ℕ) (Ω : ℤ → ℕ → K) (kind : InfKind K)
    (g : K[X]) :
    ((NodeData.ofFamily F n K Ω).construction (Conf.ofFamily F n) kind).form g =
      PolyForm.ofGerms (pointFormG (Conf.ofFamily F n) F.J Ω (F.coefZ n K)) g +
        infForm kind F.J (F.k0 n) (Conf.ofFamily F n) g :=
  NodeData.form_correct_single _ Ω _ _ _ kind (fun a _ => Conf.ofFamily_win F n a) g

/-- **Reflected families** (Liu; spec §1.2 "Reflection"): the same theorem in the variable `x` on the
reflected configuration `Conf.ofFamilyRefl` (points `±j`, symmetric orders, centre order). -/
theorem form_correct_refl [CharZero K] (F : NodeFamily) (n : ℕ) (Ω : ℤ → ℕ → K) (kind : InfKind K)
    (g : K[X]) :
    ((NodeData.ofFamily F n K Ω).construction (Conf.ofFamilyRefl F n) kind).form g =
      PolyForm.ofGerms (pointFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K)) g +
        infForm kind F.J (F.k0 n) (Conf.ofFamilyRefl F n) g :=
  NodeData.form_correct_single _ Ω _ _ _ kind (fun _ _ => rfl) g

/-! ### The FLSZ mirror sum -/

/-- **The mirror sum** (FLSZ, spec A6): `Σ_{x ≥ k₀} + ε Σ_{x ≤ −k₀}`.  The construction of `conf` plus
`ε` times the construction of the reflected configuration `conf.mirror k₀` on `g(−x)` is the core's
`mirrorFormG` on the germs of `g` plus the two polynomial parts. -/
theorem mirror_correct [CharZero K] (conf : Conf) (k0 : ℤ) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K)
    (Ω' : ℤ → ℕ → K) (c' : ℤ → K) (ε : K) (kind kind' : InfKind K)
    (hwin : ∀ a ∈ conf.pts, conf.win a = (k0 - 1 - a).toNat) (g : K[X]) :
    ((NodeData.single c Ω k0 J).construction conf kind).form g +
      ε * ((NodeData.single c' Ω' k0 J).construction (conf.mirror k0) kind').form (g.comp (-X)) =
    PolyForm.ofGerms (mirrorFormG conf k0 J Ω c Ω' c' ε) g +
      (infForm kind J k0 conf g + ε * infForm kind' J k0 (conf.mirror k0) (g.comp (-X))) := by
  rw [NodeData.form_correct_single c Ω k0 J conf kind hwin g,
    NodeData.form_correct_single c' Ω' k0 J (conf.mirror k0) kind' (fun _ _ => rfl) (g.comp (-X))]
  unfold mirrorFormG PolyForm.ofGerms
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    reflectGerm_polyGerms]
  ring

end

end CatalanCore.Uniform.Content.Generic.HOL
