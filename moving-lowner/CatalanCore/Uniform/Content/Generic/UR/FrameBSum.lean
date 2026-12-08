module

public import CatalanCore.Uniform.Content.Generic.UR.FrameB
public import CatalanCore.Uniform.Content.Generic.UR.InfForm
public import CatalanCore.Uniform.Content.Generic.UR.Decomp
public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm
public import CatalanCore.Uniform.Content.Generic.UR.Shift
public import Mathlib.Algebra.Polynomial.PartialFractions

@[expose] public section

/-!
# The frame-B class forms sum to the construction's global form (spec C4, [D] Thm D, [DNJ] (1.2)-(1.4))

`distClassForm_sum` (Theorem D, frame B, rank `r = 0`): for a twist `z ≠ 0` with `v = z^p`, `1 - v` a unit, free
constants `X' s ∈ K`, every jet order `J` and every configuration `conf` with all poles left of the start `0`
(`Conf.StartOK 0`), there is a level-1 functional `Λ'` (`Level1Fun`, near-pole set `Σ = {1, …, M/p + 1}`,
constants `Z`) such that `Σ_{k₀ < p} ℒ_{k₀} = fullForm`, as `K`-linear forms on `K[X]`, where `ℒ_{k₀}` is the frame-B class
form `distClassForm` (`R_k = R(k₀ + pY)`) and `fullForm` the core's global form (`Omega.twist (z^a X'_s)`, `c k = z^k`,
polynomial part `infForm (twisted z)`).  No hypothesis on the poles or orders of `conf`.

Proof (the papers' argument): both sides satisfy the level-0 contiguity relation `Λ(Tg) = β(g)`,
`Tg = g(x-1) - z g` (the left side by `distClassForm_sum_contig`, the right side by the recursions of the
partial-fraction coefficients `jetWeight` and of the Eulerian moments); the relation determines the form on
polynomials (`T` is triangular with diagonal `1 - z`) and, from the pole at `-1`, on every pole at an integer
`a ≤ -1` (`LamB_pp_eq`); the constants `Z 1 j` of `Λ'` are chosen so that the pole at `-1` agrees
(`cAnch`, `Rreg`; relation (4.1) of the spec).  The bridge from the core's germ reading to Laurent
coefficients is `readJet_eq`, from `Conf.poly` to partial fractions `pfd_poly`.
-/

open Polynomial
namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence

section Rec
variable {p : ℕ} [hp : Fact p.Prime] {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]}
  {K : Type*} [Field K] [Algebra ℚ_[p] K] {Z : ℤ_[p] → ℕ → K}

/-- the sum of the class functionals `Σ_{k<p} p^{-J} z^k Λ'(D^J f(k + pY))` on rational functions. -/
noncomputable def LamB (L : Level1Fun p v hv Sigma K Z 1) (z : ℚ_[p]) (J : ℕ) :
    RatFunc ℚ_[p] →ₗ[ℚ_[p]] K :=
  ∑ k ∈ Finset.range p, distClassFormR p k z J L

variable (p) in
/-- the algebra of rational functions whose poles are at the integers `a ∈ [-M, -1]`. -/
noncomputable def RM (M : ℕ) : Subalgebra ℚ_[p] (RatFunc ℚ_[p]) :=
  Algebra.adjoin ℚ_[p] ({RatFunc.X} ∪ {f | ∃ a : ℤ, -(M : ℤ) ≤ a ∧ a ≤ -1 ∧ f = pp (a : ℚ_[p]) 0})

lemma X_mem_RM (M : ℕ) : (RatFunc.X : RatFunc ℚ_[p]) ∈ RM p M :=
  Algebra.subset_adjoin (Or.inl rfl)

lemma pp_mem_RM (M : ℕ) {a : ℤ} (h1 : -(M : ℤ) ≤ a) (h2 : a ≤ -1) (j : ℕ) :
    pp (a : ℚ_[p]) j ∈ RM p M := by
  have h0 : pp (a : ℚ_[p]) 0 ∈ RM p M := Algebra.subset_adjoin (Or.inr ⟨a, h1, h2, rfl⟩)
  have : pp (a : ℚ_[p]) j = (pp (a : ℚ_[p]) 0) ^ (j + 1) := by
    unfold pp; rw [zero_add, pow_one, inv_pow]
  rw [this]
  exact (RM p M).pow_mem h0 _

lemma classSub_pp (n : ℕ) (a : ℤ) :
    classSub p n (pp (a : ℚ_[p]) 0) =
      RatFunc.C ((p : ℚ_[p])⁻¹) * pp (((a : ℚ_[p]) - n) / p) 0 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := p_ne_zero' p
  unfold classSub pp
  rw [zero_add, pow_one, pow_one, map_inv₀, map_sub, subAlg_X, subAlg_C]
  have h1 : (RatFunc.C (p : ℚ_[p]) : RatFunc ℚ_[p]) ≠ 0 := by
    rw [← RatFunc.algebraMap_eq_C]; exact (_root_.map_ne_zero _).2 hp0
  have h3 : RatFunc.C (p : ℚ_[p]) * RatFunc.C (((a : ℚ_[p]) - n) / p) =
      RatFunc.C (a : ℚ_[p]) - RatFunc.C (n : ℚ_[p]) := by
    rw [← map_mul, ← map_sub]; congr 1; field_simp
  have : RatFunc.C ((p : ℚ_[p])⁻¹) = (RatFunc.C (p : ℚ_[p]))⁻¹ := map_inv₀ _ _
  rw [this, ← mul_inv]
  congr 1
  linear_combination h3

private lemma fb_p_dvd_iff (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

/-- the near-pole set contains the lattice positions `σ = 1, …, M/p + 1` of the poles `[-M,-1]`. -/
def SigmaOK (p : ℕ) [Fact p.Prime] (Sigma : Finset ℤ_[p]) (M : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ M / p + 1 → (m : ℤ_[p]) ∈ Sigma

lemma pp_class_mem {M : ℕ} (hSig : SigmaOK p Sigma M) {n : ℕ} (hn : n < p) {a : ℤ}
    (h1 : -(M : ℤ) ≤ a) (h2 : a ≤ -1) :
    classSub p n (pp (a : ℚ_[p]) 0) ∈ DomS (polePos Sigma) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := p_ne_zero' p
  have hpz : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [classSub_pp]
  refine (DomS (polePos Sigma)).mul_mem (by rw [← RatFunc.algebraMap_eq_C]; exact (DomS _).algebraMap_mem _) ?_
  intro x hx
  by_cases hxb : (x : ℚ_[p]) = ((a : ℚ_[p]) - n) / p
  · exfalso
    apply hx
    have h3 : (p : ℤ_[p]) * x = ((a - n : ℤ) : ℤ_[p]) := by
      apply Subtype.ext
      push_cast
      have : (p : ℚ_[p]) * (x : ℚ_[p]) = (a : ℚ_[p]) - n := by rw [hxb]; field_simp
      simpa using this
    have h4 : (p : ℤ_[p]) ∣ (((n : ℤ) - a : ℤ) : ℤ_[p]) := by
      refine ⟨-x, ?_⟩
      have : (((n : ℤ) - a : ℤ) : ℤ_[p]) = -(((a - n : ℤ)) : ℤ_[p]) := by push_cast; ring
      rw [this, ← h3]; ring
    rw [fb_p_dvd_iff, map_intCast] at h4
    have h5 : ((p : ℕ) : ℤ) ∣ (n : ℤ) - a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
    obtain ⟨q, hq⟩ := h5
    have hp1 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hq1 : 1 ≤ q := by
      by_contra hcon
      push Not at hcon
      have : (p : ℤ) * q ≤ 0 := by nlinarith
      omega
    have hq2 : q ≤ ((M / p + 1 : ℕ) : ℤ) := by
      by_contra hcon
      push Not at hcon
      have e1 : ((M / p : ℕ) : ℤ) + 2 ≤ q := by push_cast at hcon; omega
      have e2 := Nat.div_add_mod M p
      have e3 := Nat.mod_lt M hp.out.pos
      have e4 : (p : ℤ) * (((M / p : ℕ) : ℤ) + 2) ≤ p * q := mul_le_mul_of_nonneg_left e1 hp1.le
      have e5 : (p : ℤ) * ((M / p : ℕ) : ℤ) + (M % p : ℕ) = M := by exact_mod_cast e2
      have e6 : ((M % p : ℕ) : ℤ) < p := by exact_mod_cast e3
      have hnn : (n : ℤ) + 1 ≤ p := by exact_mod_cast hn
      linarith
    have hxq : x = -((q.toNat : ℕ) : ℤ_[p]) := by
      have h6 : (p : ℤ_[p]) * (x + (q : ℤ_[p])) = 0 := by
        have : (((n : ℤ) - a : ℤ) : ℤ_[p]) = (p : ℤ_[p]) * (q : ℤ_[p]) := by
          rw [hq]; push_cast; ring
        have h7 : ((a - n : ℤ) : ℤ_[p]) = -(((n : ℤ) - a : ℤ) : ℤ_[p]) := by push_cast; ring
        rw [mul_add, h3, h7, this]; ring
      have h8 := (mul_eq_zero.1 h6).resolve_left hpz
      have h9 : ((q.toNat : ℕ) : ℤ_[p]) = (q : ℤ_[p]) := by
        have : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (fun t : ℤ => (t : ℤ_[p])) this
      rw [h9]; linear_combination h8
    rw [mem_polePos, hxq, neg_neg]
    exact hSig q.toNat (by omega) (by omega)
  · exact pp_reg (fun h => hxb h.symm) 0


lemma RM_ev {M : ℕ} (hSig : SigmaOK p Sigma M) {n : ℕ} (hn : n < p) :
    ∀ g ∈ RM p M, classSub p n g ∈ DomS (polePos Sigma) := by
  intro g hg
  have hle : RM p M ≤ (DomS (polePos Sigma)).comap (classSub p n) := by
    unfold RM
    refine Algebra.adjoin_le ?_
    rintro f (hf | ⟨a, h1, h2, rfl⟩)
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      show classSub p n RatFunc.X ∈ DomS (polePos Sigma)
      unfold classSub
      rw [subAlg_X]
      refine (DomS (polePos Sigma)).add_mem
        (by rw [← RatFunc.algebraMap_eq_C]; exact (DomS _).algebraMap_mem _)
        ((DomS (polePos Sigma)).mul_mem
          (by rw [← RatFunc.algebraMap_eq_C]; exact (DomS _).algebraMap_mem _)
          (regZ_mem_DomS X_mem_RegZ))
    · exact pp_class_mem hSig hn h1 h2
  exact hle hg

lemma laurent_pp (r b : ℚ_[p]) (j : ℕ) : RatFunc.laurent r (pp b j) = pp (b - r) j := by
  unfold pp
  rw [map_inv₀, map_pow, map_sub, RatFunc.laurent_X, RatFunc.laurent_C]
  have : (RatFunc.X + RatFunc.C r - RatFunc.C b : RatFunc ℚ_[p]) = RatFunc.X - RatFunc.C (b - r) := by
    rw [map_sub]; ring
  rw [this]

lemma classDData_B0 (z : ℚ_[p]) (J : ℕ) : (classDData p z J).B0 = 1 := Fintype.prod_empty _

lemma classDData_A0 (z : ℚ_[p]) (J : ℕ) : (classDData p z J).A0 = 1 := Fintype.prod_empty _

/-- the level-0 datum `(z; ; ; J)`: `T0 g = g(x-1) - z g`. -/
lemma classDData_T0 (z : ℚ_[p]) (J : ℕ) (g : RatFunc ℚ_[p]) :
    (classDData p z J).T0 g = RatFunc.laurent (-1) g - RatFunc.C z * g := by
  have hz : (classDData p z J).z = z := rfl
  unfold DData.T0
  rw [classDData_B0, classDData_A0, hz]; simp

lemma classDData_beta0 (z : ℚ_[p]) (J : ℕ) (g : RatFunc ℚ_[p]) :
    (classDData p z J).beta0 g = (J.factorial : ℚ_[p]) * ccn (-1) (J : ℤ) g := by
  have hi : (classDData p z J).i = J := rfl
  unfold DData.beta0 jet0
  rw [classDData_B0, hi, one_mul]; rfl

/-- **Level-0 contiguity for the sum of the class functionals** on the algebra `RM`. -/
lemma LamB_contig {M : ℕ} (hSig : SigmaOK p Sigma M) (L : Level1Fun p v hv Sigma K Z 1)
    (z : ℚ_[p]) (J : ℕ) (hvz : (v : ℚ_[p]) = z ^ p) {g : RatFunc ℚ_[p]} (hg : g ∈ RM p M)
    (hreg : RegAt (-1) g) (hT : RatFunc.laurent (-1) g - RatFunc.C z * g ∈ RM p M) :
    LamB L z J (RatFunc.laurent (-1) g - RatFunc.C z * g) =
      ((J.factorial : ℚ_[p]) * ccn (-1) (J : ℤ) g) • (1 : K) := by
  have := distClassForm_sum_contig L z J hvz (RM p M) (X_mem_RM M) (fun g hg n hn => RM_ev hSig hn g hg)
    g hg (by
      obtain ⟨φ, hφ, _⟩ := regular_expansion (-1) g hreg
      refine ⟨φ, ?_⟩
      rw [jet0, classDData_B0, one_mul]; exact hφ) (by rw [classDData_T0]; exact hT)
  rw [classDData_T0, classDData_beta0] at this
  rw [← this]
  simp only [LamB, LinearMap.sum_apply]


/-- `ν_j = ∏_{i<J} (-(j+i+1))`, the Pochhammer factor of `D^J (x-a)^{-(j+1)}`. -/
noncomputable def nuQ (J j : ℕ) : ℚ_[p] := ∏ i ∈ Finset.range J, (-(((j + i : ℕ) : ℚ_[p]) + 1))

lemma ratD_iter_pp' (a : ℚ_[p]) (j J : ℕ) :
    ratD^[J] (pp a j) = (nuQ (p := p) J j) • pp a (j + J) := by
  induction J with
  | zero => simp [nuQ]
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih, ratD_smul, ratD_pp, smul_smul]
    unfold nuQ
    rw [Finset.prod_range_succ, ← add_assoc]

lemma beta_pp {a : ℤ} (ha : a ≠ -1) (j J : ℕ) :
    (J.factorial : ℚ_[p]) * ccn (-1) (J : ℤ) (pp (a : ℚ_[p]) j) =
      nuQ J j * (((-1 - (a : ℚ_[p])) ^ (j + J + 1))⁻¹) := by
  have hne : (a : ℚ_[p]) ≠ -1 := by
    intro h; apply ha; exact_mod_cast h
  have hreg : RegAt (-1) (pp (a : ℚ_[p]) j) := pp_reg hne j
  rw [← ccn_iter_zero J hreg, ratD_iter_pp', map_smul, ccn_zero_pp (-1) (a : ℚ_[p]) (Ne.symm hne)]
  simp [smul_eq_mul]


/-- the twist coefficient `c(k) = z^k` of the global sum, in `K`. -/
noncomputable def cz (K : Type*) [Field K] [Algebra ℚ_[p] K] (z : ℚ_[p]) : ℤ → K :=
  fun k => (algebraMap ℚ_[p] K z) ^ k

lemma fallInt_cast (J j : ℕ) :
    ((fallInt (-(1 + (j : ℤ))) J : ℤ) : K) = algebraMap ℚ_[p] K (nuQ J j) := by
  unfold fallInt nuQ
  rw [map_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  ring

lemma hrat_step {z : ℚ_[p]} (hz : z ≠ 0) (a : ℤ) (ha : a ≤ -2) (s : ℕ) :
    algebraMap ℚ_[p] K z * hrat (cz K z) a (-1 - a).toNat s =
      hrat (cz K z) (a + 1) (-1 - (a + 1)).toNat s + (((-1 - a : ℤ) : K) ^ (-(s : ℤ))) := by
  have hzK : algebraMap ℚ_[p] K z ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).2 hz
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (-1 - a).toNat = N' + 1 := ⟨(-2 - a).toNat, by omega⟩
  have hN'' : (-1 - (a + 1)).toNat = N' := by omega
  have hNa : ((N' + 1 : ℕ) : ℤ) = -1 - a := by omega
  rw [hN', hN'']
  unfold hrat
  rw [Finset.sum_Icc_succ_top (by omega), mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold cz
    rw [← mul_assoc]
    congr 1
    rw [show a + 1 + (i : ℤ) = (a + (i : ℤ)) + 1 by ring, zpow_add_one₀ hzK, mul_comm]
  · unfold cz
    have : a + ((N' + 1 : ℕ) : ℤ) = -1 := by omega
    rw [this, ← mul_assoc, zpow_neg_one, mul_inv_cancel₀ hzK, one_mul, hNa]

lemma jetWeight_step {z : ℚ_[p]} (hz : z ≠ 0) (J : ℕ) (X : ℕ → K) (a : ℤ) (ha : a ≤ -2) (j : ℕ) :
    jetWeight J (Omega.twist (cz K z) X) (cz K z) (a + 1) (-1 - (a + 1)).toNat j =
      algebraMap ℚ_[p] K z * jetWeight J (Omega.twist (cz K z) X) (cz K z) a (-1 - a).toNat j +
        algebraMap ℚ_[p] K (nuQ J j * (((-1 - (a : ℚ_[p])) ^ (j + J + 1))⁻¹)) := by
  have hzK : algebraMap ℚ_[p] K z ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).2 hz
  have h := hrat_step (K := K) hz a ha (J + 1 + j)
  have hc : cz K z (a + 1) = algebraMap ℚ_[p] K z * cz K z a := by
    unfold cz; rw [zpow_add_one₀ hzK, mul_comm]
  have e : (((-1 - a : ℤ) : K)) ^ (-((J + 1 + j : ℕ) : ℤ)) =
      algebraMap ℚ_[p] K (((-1 - (a : ℚ_[p])) ^ (j + J + 1))⁻¹) := by
    have hb : ((-1 - a : ℤ) : K) = algebraMap ℚ_[p] K (-1 - (a : ℚ_[p])) := by simp
    rw [show J + 1 + j = j + J + 1 by omega, zpow_neg, zpow_natCast, map_inv₀ (algebraMap ℚ_[p] K), map_pow (algebraMap ℚ_[p] K), hb]
  unfold jetWeight
  rw [fallInt_cast (p := p) (K := K) J j, map_mul (algebraMap ℚ_[p] K), ← e]
  simp only [Omega.twist]
  rw [hc]
  push_cast at h ⊢
  linear_combination (algebraMap ℚ_[p] K (nuQ J j)) * h


lemma LamB_C_mul (L : Level1Fun p v hv Sigma K Z 1) (z : ℚ_[p]) (J : ℕ) (f : RatFunc ℚ_[p]) :
    LamB L z J (RatFunc.C z * f) = z • LamB L z J f := by
  rw [← RatFunc.smul_eq_C_mul, map_smul]

/-- **The pole recursion**: from the anchor at the pole `-1`, `Λ_B (x - a)^{-(j+1)}` equals the
construction's pole coefficient for every integer `a ∈ [-M, -1]`. -/
lemma LamB_pp_eq {M : ℕ} (hSig : SigmaOK p Sigma M) (L : Level1Fun p v hv Sigma K Z 1)
    {z : ℚ_[p]} (hz : z ≠ 0) (J : ℕ) (hvz : (v : ℚ_[p]) = z ^ p) (X : ℕ → K)
    (hanc : ∀ j, LamB L z J (pp (((-1 : ℤ)) : ℚ_[p]) j) =
      jetWeight J (Omega.twist (cz K z) X) (cz K z) (-1) 0 j) :
    ∀ n : ℕ, n + 1 ≤ M → ∀ j, LamB L z J (pp (((-1 - (n : ℤ) : ℤ)) : ℚ_[p]) j) =
      jetWeight J (Omega.twist (cz K z) X) (cz K z) (-1 - (n : ℤ)) (-1 - (-1 - (n : ℤ))).toNat j := by
  have hzK : algebraMap ℚ_[p] K z ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).2 hz
  intro n
  induction n with
  | zero => intro _ j; simpa using hanc j
  | succ n ih =>
    intro hn j
    have ih' := ih (by omega) j
    set a : ℤ := -1 - ((n + 1 : ℕ) : ℤ) with ha
    have ha2 : a ≤ -2 := by omega
    have hne : a ≠ -1 := by omega
    have hmem : pp ((a : ℤ) : ℚ_[p]) j ∈ RM p M :=
      pp_mem_RM M (by omega) (by omega) j
    have hmem1 : pp (((a + 1 : ℤ)) : ℚ_[p]) j ∈ RM p M :=
      pp_mem_RM M (by omega) (by omega) j
    have hreg : RegAt (-1) (pp ((a : ℤ) : ℚ_[p]) j) := by
      refine pp_reg ?_ j
      intro h; apply hne; exact_mod_cast h
    have hlau : RatFunc.laurent (-1) (pp ((a : ℤ) : ℚ_[p]) j) = pp (((a + 1 : ℤ)) : ℚ_[p]) j := by
      rw [laurent_pp]; congr 1; push_cast; ring
    have hT : RatFunc.laurent (-1) (pp ((a : ℤ) : ℚ_[p]) j) - RatFunc.C z * pp ((a : ℤ) : ℚ_[p]) j
        ∈ RM p M := by
      rw [hlau]
      refine (RM p M).sub_mem hmem1 ((RM p M).mul_mem ?_ hmem)
      rw [← RatFunc.algebraMap_eq_C]; exact (RM p M).algebraMap_mem _
    have key := LamB_contig hSig L z J hvz hmem hreg hT
    rw [hlau, map_sub, LamB_C_mul, beta_pp hne j J] at key
    have e1 : (a + 1 : ℤ) = -1 - (n : ℤ) := by omega
    rw [e1] at key
    rw [ih'] at key
    have hs := jetWeight_step (K := K) hz J X a ha2 j
    have e2 : (-1 - (a + 1)).toNat = (-1 - (-1 - (n : ℤ))).toNat := by rw [e1]
    rw [e2, e1] at hs
    have e3 : (-1 - a).toNat = (-1 - (-1 - ((n + 1 : ℕ) : ℤ))).toNat := rfl
    rw [← e3]
    have key' : algebraMap ℚ_[p] K z * LamB L z J (pp ((a : ℤ) : ℚ_[p]) j) =
        algebraMap ℚ_[p] K z * jetWeight J (Omega.twist (cz K z) X) (cz K z) a (-1 - a).toNat j := by
      have h5 : (z • LamB L z J (pp ((a : ℤ) : ℚ_[p]) j) : K) =
          algebraMap ℚ_[p] K z * LamB L z J (pp ((a : ℤ) : ℚ_[p]) j) := Algebra.smul_def _ _
      have h6 : ((nuQ J j * (((-1 - (a : ℚ_[p])) ^ (j + J + 1))⁻¹) : ℚ_[p]) • (1 : K)) =
          algebraMap ℚ_[p] K (nuQ J j * (((-1 - (a : ℚ_[p])) ^ (j + J + 1))⁻¹)) := by
        rw [Algebra.smul_def, mul_one]
      rw [h6] at key
      rw [h5] at key
      linear_combination (-1 : K) * key + hs
    exact mul_left_cancel₀ hzK key'


section EulerPoly
variable (K) in
/-- the level-0 Euler functional on `ℚ_p`-polynomials: `Λ_c(D^J g)` with the Eulerian moments of `z`. -/
noncomputable def Gm (z : ℚ_[p]) (J : ℕ) : ℚ_[p][X] →ₗ[ℚ_[p]] K :=
  Polynomial.lsum (fun d => LinearMap.toSpanSingleton ℚ_[p] K
    (Lc (eulerMom (algebraMap ℚ_[p] K z)) (derivative^[J] (X ^ d : K[X]))))

lemma Gm_eq (z : ℚ_[p]) (J : ℕ) (q : ℚ_[p][X]) :
    Gm K z J q = Lc (eulerMom (algebraMap ℚ_[p] K z)) (derivative^[J] (q.map (algebraMap ℚ_[p] K))) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg, Polynomial.map_add, iterate_map_add, map_add]
  | monomial d c =>
    rw [Gm, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
    simp only [LinearMap.toSpanSingleton_apply, Polynomial.map_monomial]
    have : (Polynomial.monomial d (algebraMap ℚ_[p] K c) : K[X]) = algebraMap ℚ_[p] K c • (X ^ d : K[X]) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [this, iterate_derivative_smul, map_smul, smul_eq_mul, Algebra.smul_def]

lemma ev_shift_pow {zK : K} (hz1 : zK ≠ 1) (d : ℕ) :
    Lc (eulerMom zK) (X ^ d : K[X]) - zK * Lc (eulerMom zK) ((X ^ d : K[X]).comp (X + 1)) =
      (X ^ d : K[X]).eval 0 := by
  have h1 : ((X ^ d : K[X]).comp (X + 1)) = ∑ i ∈ Finset.range (d + 1), (d.choose i : K) • (X ^ i : K[X]) := by
    rw [pow_comp, X_comp, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, Polynomial.smul_eq_C_mul, mul_comm]
    simp
  have h2 : Lc (eulerMom zK) ((X ^ d : K[X]).comp (X + 1)) =
      ∑ i ∈ Finset.range (d + 1), (d.choose i : K) * eulerMom zK i := by
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Lc_X_pow, smul_eq_mul]
  rw [h2, Lc_X_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, eval_pow, eval_X]
  have := eulerMom_rec hz1 d
  have h0 : (0 : K) ^ d = if d = 0 then 1 else 0 := by
    split_ifs with h
    · simp [h]
    · exact zero_pow h
  rw [h0]
  linear_combination this

lemma ev_shift {zK : K} (hz1 : zK ≠ 1) (P : K[X]) :
    Lc (eulerMom zK) P - zK * Lc (eulerMom zK) (P.comp (X + 1)) = P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_comp, map_add, map_add, eval_add, ← hf, ← hg]; ring
  | monomial d c =>
    have hmon : (Polynomial.monomial d c : K[X]) = c • (X ^ d : K[X]) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    have := ev_shift_pow hz1 d
    rw [hmon, smul_comp, map_smul, map_smul, eval_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination c * this

lemma ev_shift' {zK : K} (hz1 : zK ≠ 1) (Q : K[X]) :
    Lc (eulerMom zK) (Q.comp (X - 1)) - zK * Lc (eulerMom zK) Q = Q.eval (-1) := by
  have := ev_shift hz1 (Q.comp (X - 1))
  rw [comp_assoc] at this
  have e : ((X - 1 : K[X]).comp (X + 1)) = X := by simp
  rw [e, comp_X, eval_comp] at this
  simpa using this

lemma iter_deriv_comp (J : ℕ) (g : K[X]) :
    derivative^[J] (g.comp (X - 1)) = (derivative^[J] g).comp (X - 1) := by
  induction J generalizing g with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp]
    simp only [derivative_sub, derivative_X, derivative_one, sub_zero, one_mul]
    exact ih _

lemma polyE {zK : K} (hz1 : zK ≠ 1) (J : ℕ) (g : K[X]) :
    Lc (eulerMom zK) (derivative^[J] (g.comp (X - 1))) - zK * Lc (eulerMom zK) (derivative^[J] g) =
      (derivative^[J] g).eval (-1) := by
  rw [iter_deriv_comp]; exact ev_shift' hz1 _


lemma ccn_zero_algebraMap (a : ℚ_[p]) (P : ℚ_[p][X]) :
    ccn a 0 (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P) = P.eval a := by
  obtain ⟨φ, hφ, h0⟩ := regular_expansion a (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P)
    (regAt_algebraMap_poly a P)
  show (coeA (RatFunc.laurent a _)).coeff 0 = _
  rw [hφ, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  simp [RatFunc.eval_algebraMap]

lemma beta_poly (J : ℕ) (q : ℚ_[p][X]) :
    (J.factorial : ℚ_[p]) * ccn (-1) (J : ℤ) (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q) =
      (derivative^[J] q).eval (-1) := by
  rw [← ccn_iter_zero J (regAt_algebraMap_poly (-1) q)]
  have : ratD^[J] (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q) =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (derivative^[J] q) := by
    rw [← ratDJ_apply, ratDJ_algebraMap]
  rw [this, ccn_zero_algebraMap]

lemma algebraMap_mem_RM (M : ℕ) (q : ℚ_[p][X]) : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q ∈ RM p M := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (RM p M).add_mem hf hg
  | monomial d c =>
    have : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Polynomial.monomial d c) =
        c • (RatFunc.X : RatFunc ℚ_[p]) ^ d := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
    rw [this]
    exact (RM p M).smul_mem ((RM p M).pow_mem (X_mem_RM M) d) c


lemma Gm_T (z : ℚ_[p]) (hz1 : algebraMap ℚ_[p] K z ≠ 1) (J : ℕ) (q : ℚ_[p][X]) :
    Gm K z J (q.comp (X - 1) - C z * q) = ((derivative^[J] q).eval (-1)) • (1 : K) := by
  set ι := algebraMap ℚ_[p] K with hι
  have hmapc : (q.comp (X - 1)).map ι = (q.map ι).comp (X - 1) := by
    rw [Polynomial.map_comp]; simp
  have hD : ∀ P : ℚ_[p][X], (derivative^[J] P).map ι = derivative^[J] (P.map ι) := by
    intro P
    induction J generalizing P with
    | zero => rfl
    | succ J ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Polynomial.derivative_map]
  rw [Gm_eq, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hmapc, iterate_map_sub,
    iterate_derivative_C_mul, ← Polynomial.smul_eq_C_mul, map_sub, map_smul, smul_eq_mul]
  have := polyE hz1 J (q.map ι)
  rw [this, ← hD, Polynomial.eval_map, Algebra.smul_def, mul_one]
  have e : (-1 : K) = ι (-1) := by simp
  rw [e, Polynomial.eval₂_at_apply]

lemma LamB_poly_T {M : ℕ} (hSig : SigmaOK p Sigma M) (L : Level1Fun p v hv Sigma K Z 1)
    (z : ℚ_[p]) (J : ℕ) (hvz : (v : ℚ_[p]) = z ^ p) (q : ℚ_[p][X]) :
    LamB L z J (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (q.comp (X - 1) - C z * q)) =
      ((derivative^[J] q).eval (-1)) • (1 : K) := by
  have hl : RatFunc.laurent (-1) (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q) -
      RatFunc.C z * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (q.comp (X - 1) - C z * q) := by
    rw [RatFunc.laurent_algebraMap, map_sub, map_mul, RatFunc.algebraMap_C, Polynomial.taylor_apply]
    simp [sub_eq_add_neg]
  have := LamB_contig hSig L z J hvz (algebraMap_mem_RM M q) (regAt_algebraMap_poly (-1) q)
    (by rw [hl]; exact algebraMap_mem_RM M _)
  rw [hl, beta_poly] at this
  exact this

lemma LamB_poly {M : ℕ} (hSig : SigmaOK p Sigma M) (L : Level1Fun p v hv Sigma K Z 1)
    {z : ℚ_[p]} (hz1 : z ≠ 1) (J : ℕ) (hvz : (v : ℚ_[p]) = z ^ p) (q : ℚ_[p][X]) :
    LamB L z J (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q) = Gm K z J q := by
  have hz1K : algebraMap ℚ_[p] K z ≠ 1 := by
    intro h; apply hz1
    exact (algebraMap ℚ_[p] K).injective (by rw [h, map_one])
  set F : ℚ_[p][X] →ₗ[ℚ_[p]] K :=
    (LamB L z J) ∘ₗ ((IsScalarTower.toAlgHom ℚ_[p] ℚ_[p][X] (RatFunc ℚ_[p])).toLinearMap) - Gm K z J with hF
  have hFapp : ∀ q, F q = LamB L z J (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q) - Gm K z J q := fun q => rfl
  have hFT : ∀ q, F (q.comp (X - 1) - C z * q) = 0 := by
    intro q
    rw [hFapp, LamB_poly_T hSig L z J hvz, Gm_T z hz1K J, sub_self]
  suffices h : ∀ m, F (X ^ m) = 0 by
    have : F q = 0 := by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add, hf, hg, add_zero]
      | monomial d c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, h, smul_zero]
    rw [hFapp] at this
    exact sub_eq_zero.1 this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hT := hFT (X ^ m)
    have hpoly : ((X ^ m : ℚ_[p][X]).comp (X - 1) - C z * X ^ m) =
        (∑ i ∈ Finset.range (m + 1), (((-1 : ℚ_[p]) ^ (m - i) * (m.choose i : ℚ_[p])) • (X ^ i : ℚ_[p][X]))) -
          z • (X ^ m : ℚ_[p][X]) := by
      rw [pow_comp, X_comp, show (X - 1 : ℚ_[p][X]) = X + (-1) by ring, add_pow, Polynomial.smul_eq_C_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.smul_eq_C_mul]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
    rw [hpoly, map_sub, map_sum, map_smul, Finset.sum_range_succ] at hT
    have h0 : ∑ i ∈ Finset.range m, F ((((-1 : ℚ_[p]) ^ (m - i) * (m.choose i : ℚ_[p])) • (X ^ i : ℚ_[p][X]))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [map_smul, ih i (Finset.mem_range.1 hi), smul_zero]
    rw [h0, zero_add, map_smul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_smul] at hT
    have : (1 - z) • F (X ^ m) = 0 := by rw [sub_smul, one_smul]; exact hT
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hz1
    · exact h

end EulerPoly

end Rec

section Laurent
variable {F : Type*} [Field F]

lemma facSer_mul {δ : F} (hδ : δ ≠ 0) :
    (PowerSeries.X + PowerSeries.C δ) * facSer δ = 1 := by
  ext n
  rw [add_mul, map_add]
  cases n with
  | zero =>
    simp [facSer, PowerSeries.coeff_zero_eq_constantCoeff_apply, hδ]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [facSer, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
    have e1 : δ ^ (-((n : ℤ) + 1)) = δ * δ ^ (-(((n + 1 : ℕ) : ℤ) + 1)) := by
      rw [← zpow_one_add₀ hδ]
      congr 1
    rw [e1, pow_succ]
    ring

lemma coe_facSer {δ : F} (hδ : δ ≠ 0) :
    ((facSer δ : PowerSeries F) : LaurentSeries F) =
      ((HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) + HahnSeries.C δ)⁻¹ := by
  have h := congrArg (fun f : PowerSeries F => (f : LaurentSeries F)) (facSer_mul hδ)
  simp only [PowerSeries.coe_mul, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C,
    PowerSeries.coe_one] at h
  exact eq_inv_of_mul_eq_one_right h

lemma coe_facPow {δ : F} (hδ : δ ≠ 0) (o : ℤ) :
    ((facPow δ o : PowerSeries F) : LaurentSeries F) =
      ((HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) + HahnSeries.C δ) ^ o := by
  unfold facPow
  split_ifs with ho
  · rw [PowerSeries.coe_pow, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C]
    rw [← zpow_natCast]; congr 1; omega
  · rw [PowerSeries.coe_pow, coe_facSer hδ, ← zpow_natCast, ← zpow_neg_one, ← zpow_mul]
    congr 1; omega

end Laurent

section Bridge
open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence
variable {p : ℕ} [hp : Fact p.Prime]

/-- the weight `R(t) = ∏_b (t - b)^{ord b}` of a configuration, over `ℚ_p`. -/
noncomputable def Rq (p : ℕ) [Fact p.Prime] (conf : Conf) : RatFunc ℚ_[p] :=
  ∏ b ∈ conf.pts, (RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ conf.ord b

lemma coeA_C (c : ℚ_[p]) : coeA (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, coeA_poly, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]

lemma coeA_X : coeA (RatFunc.X : RatFunc ℚ_[p]) = HahnSeries.single (1 : ℤ) (1 : ℚ_[p]) := RatFunc.coe_X

lemma coeA_laurent_lin (a b : ℚ_[p]) :
    coeA (RatFunc.laurent a (RatFunc.X - RatFunc.C b)) =
      HahnSeries.single (1 : ℤ) (1 : ℚ_[p]) + HahnSeries.C (a - b) := by
  rw [map_sub, RatFunc.laurent_X, RatFunc.laurent_C, map_sub, map_add, coeA_X, coeA_C, coeA_C, map_sub]
  ring

lemma jetGerm_eq (a : ℚ_[p]) (g : ℚ_[p][X]) :
    jetGerm a g = ((taylor a g : ℚ_[p][X]) : PowerSeries ℚ_[p]) := by
  ext i; simp [jetGerm]

lemma laurent_Rq (conf : Conf) (a : ℤ) (ha : a ∈ conf.pts) (d : ℕ) :
    coeA (RatFunc.laurent (a : ℚ_[p]) (Rq p conf * RatFunc.X ^ d)) =
      HahnSeries.single (conf.ord a) (1 : ℚ_[p]) *
        HahnSeries.ofPowerSeries ℤ ℚ_[p] (Conf.Ureg (K := ℚ_[p]) conf a *
          jetGerm (a : ℚ_[p]) ((X : ℚ_[p][X]) ^ d)) := by
  have hX : (RatFunc.X : RatFunc ℚ_[p]) ^ d = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ d) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [map_mul, map_mul, hX, RatFunc.laurent_algebraMap, coeA_poly, jetGerm_eq, PowerSeries.coe_mul]
  unfold Rq
  rw [map_prod, map_prod, ← Finset.mul_prod_erase _ _ ha]
  have h1 : coeA (RatFunc.laurent (a : ℚ_[p]) ((RatFunc.X - RatFunc.C (a : ℚ_[p])) ^ conf.ord a)) =
      HahnSeries.single (conf.ord a) (1 : ℚ_[p]) := by
    rw [map_zpow₀, map_zpow₀, coeA_laurent_lin, sub_self, map_zero, add_zero, ← RatFunc.single_zpow]
  have h2 : (∏ b ∈ conf.pts.erase a,
      coeA (RatFunc.laurent (a : ℚ_[p]) ((RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ conf.ord b))) =
      HahnSeries.ofPowerSeries ℤ ℚ_[p] (Conf.Ureg (K := ℚ_[p]) conf a) := by
    unfold Conf.Ureg
    rw [map_prod]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hne : (((a - b : ℤ)) : ℚ_[p]) ≠ 0 := by
      have : a - b ≠ 0 := sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hb) h.symm)
      exact_mod_cast this
    rw [map_zpow₀, map_zpow₀, coeA_laurent_lin, coe_facPow hne]
    congr 2
    push_cast; rfl
  rw [h1, h2, mul_assoc]

section MapK
variable {K : Type*} [Field K] [Algebra ℚ_[p] K]

lemma facSer_map (ι : ℚ_[p] →+* K) (δ : ℚ_[p]) :
    facSer (ι δ) = PowerSeries.map ι (facSer δ) := by
  ext n
  simp [facSer, map_zpow₀]

lemma facPow_map (ι : ℚ_[p] →+* K) (δ : ℚ_[p]) (o : ℤ) :
    facPow (ι δ) o = PowerSeries.map ι (facPow δ o) := by
  unfold facPow
  split_ifs
  · simp
  · simp [facSer_map]

lemma Ureg_map (conf : Conf) (a : ℤ) :
    Conf.Ureg (K := K) conf a = PowerSeries.map (algebraMap ℚ_[p] K) (Conf.Ureg (K := ℚ_[p]) conf a) := by
  unfold Conf.Ureg
  rw [map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  have : (((a - b : ℤ)) : K) = algebraMap ℚ_[p] K (((a - b : ℤ)) : ℚ_[p]) := by simp
  rw [this, facPow_map]

lemma jetGerm_map (a : ℚ_[p]) (g : ℚ_[p][X]) :
    jetGerm (algebraMap ℚ_[p] K a) (g.map (algebraMap ℚ_[p] K)) =
      PowerSeries.map (algebraMap ℚ_[p] K) (jetGerm a g) := by
  ext i
  simp [jetGerm, Polynomial.taylor_coeff, Polynomial.hasseDeriv_map]

  exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _


/-- **The core's local reading is the Laurent coefficient**: `ℒ_a(germ of x^d)` is
`Σ_{t < m_a} jetWeight_t · ι (cc_a^t (R x^d))`. -/
lemma readJet_eq (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (ha : a ∈ conf.pts)
    (d : ℕ) :
    conf.readJet J Ω c a (jetGerm ((a : ℤ) : K) ((X : K[X]) ^ d)) =
      ∑ t ∈ Finset.range (conf.poleOrd a),
        jetWeight J Ω c a (conf.win a) t *
          algebraMap ℚ_[p] K (cc ((a : ℤ) : ℚ_[p]) t (Rq p conf * RatFunc.X ^ d)) := by
  unfold Conf.readJet
  rw [readJetU_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  congr 1
  have ht' := Finset.mem_range.1 ht
  set m := conf.poleOrd a with hm
  have hord : conf.ord a = -(m : ℤ) := by
    have : 0 < (-(conf.ord a)).toNat := ht'.trans_le' (Nat.zero_le _)
    rw [hm, Conf.poleOrd]; omega
  have hX : (X : K[X]) ^ d = ((X : ℚ_[p][X]) ^ d).map (algebraMap ℚ_[p] K) := by simp
  have h1 : jetGerm ((a : ℤ) : K) ((X : K[X]) ^ d) =
      PowerSeries.map (algebraMap ℚ_[p] K) (jetGerm ((a : ℤ) : ℚ_[p]) ((X : ℚ_[p][X]) ^ d)) := by
    have : ((a : ℤ) : K) = algebraMap ℚ_[p] K ((a : ℤ) : ℚ_[p]) := by simp
    rw [hX, this, jetGerm_map]
  rw [h1, Ureg_map (p := p) (K := K)]
  set U := Conf.Ureg (K := ℚ_[p]) conf a
  set G := jetGerm ((a : ℤ) : ℚ_[p]) ((X : ℚ_[p][X]) ^ d)
  have hP : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m - 1 - t),
      PowerSeries.coeff x.2 (PowerSeries.map (algebraMap ℚ_[p] K) U) *
        PowerSeries.coeff x.1 (PowerSeries.map (algebraMap ℚ_[p] K) G) =
      algebraMap ℚ_[p] K (PowerSeries.coeff (m - 1 - t) (U * G)) := by
    rw [mul_comm U G, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, PowerSeries.coeff_map, PowerSeries.coeff_map, mul_comm]
  rw [hP]
  congr 1
  rw [cc_apply, laurent_Rq conf a ha d, HahnSeries.coeff_single_mul, one_mul, hord]
  have : (-((t : ℤ) + 1) - -(m : ℤ)) = ((m - 1 - t : ℕ) : ℤ) := by omega
  rw [this, LaurentSeries.coeff_coe_powerSeries]

end MapK

section PFD

lemma natDegree_den (conf : Conf) :
    (Conf.den (K := ℚ_[p]) conf).natDegree = ∑ k ∈ conf.pts, conf.poleOrd k := by
  unfold Conf.den Conf.poleOrd
  rw [Polynomial.natDegree_prod_of_monic conf.pts (fun b : ℤ => (X - C (b : ℚ_[p])) ^ (-conf.ord b).toNat)
    (fun b _ => (monic_X_sub_C (b : ℚ_[p])).pow _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- **Partial fractions of `x^d · num / den`** with the polynomial part identified with the core's
`Conf.poly`. -/
lemma pfd_poly (conf : Conf) (d : ℕ) :
    ∃ r : ℤ → ℕ → ℚ_[p],
      (X ^ d * Conf.num (K := ℚ_[p]) conf : ℚ_[p][X]) =
        conf.poly (K := ℚ_[p]) (X ^ d) * Conf.den (K := ℚ_[p]) conf +
          ∑ i ∈ conf.pts, ∑ j ∈ Finset.range (conf.poleOrd i),
            C (r i j) * (X - C (i : ℚ_[p])) ^ j *
              ∏ k ∈ conf.pts.erase i, (X - C (k : ℚ_[p])) ^ (conf.poleOrd k) := by
  classical
  obtain ⟨q, r, hr, hq⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (R := ℚ_[p])
    (X ^ d * Conf.num (K := ℚ_[p]) conf) (s := conf.pts) (g := fun b : ℤ => (X - C (b : ℚ_[p])))
    (fun b _ => monic_X_sub_C _)
    (fun a _ b _ hab => by
      have : (a : ℚ_[p]) ≠ b := by exact_mod_cast hab
      exact isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.2 this)))
    conf.poleOrd
  have hden : Conf.den (K := ℚ_[p]) conf = ∏ i ∈ conf.pts, (X - C (i : ℚ_[p])) ^ conf.poleOrd i := rfl
  have hr0 : ∀ i ∈ conf.pts, ∀ j : Fin (conf.poleOrd i), r i j = C ((r i j).coeff 0) := by
    intro i hi j
    exact eq_C_of_degree_le_zero (by
      have := hr i hi j
      rw [degree_X_sub_C] at this
      exact Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using this))
  refine ⟨fun i j => if h : j < conf.poleOrd i then (r i ⟨j, h⟩).coeff 0 else 0, ?_⟩
  set S := ∑ i ∈ conf.pts, ∑ j ∈ Finset.range (conf.poleOrd i),
      C (if h : j < conf.poleOrd i then (r i ⟨j, h⟩).coeff 0 else 0) * (X - C (i : ℚ_[p])) ^ j *
        ∏ k ∈ conf.pts.erase i, (X - C (k : ℚ_[p])) ^ (conf.poleOrd k) with hS
  have hSeq : ∑ i ∈ conf.pts, ∑ j : Fin (conf.poleOrd i), r i j * (X - C (i : ℚ_[p])) ^ j.val *
      ∏ k ∈ conf.pts.erase i, (X - C (k : ℚ_[p])) ^ (conf.poleOrd k) = S := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => C (if h : j < conf.poleOrd i then (r i ⟨j, h⟩).coeff 0 else 0) *
      (X - C (i : ℚ_[p])) ^ j * ∏ k ∈ conf.pts.erase i, (X - C (k : ℚ_[p])) ^ (conf.poleOrd k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.2, ↓reduceDIte]
    rw [← hr0 i hi j]
  rw [hSeq] at hq
  have hdeg : S.degree < (Conf.den (K := ℚ_[p]) conf).degree := by
    have hN : (Conf.den (K := ℚ_[p]) conf).degree = ((∑ k ∈ conf.pts, conf.poleOrd k : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree (Conf.den_monic (K := ℚ_[p]) conf).ne_zero, natDegree_den]
    rw [hN]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := j + ∑ k ∈ conf.pts.erase i, conf.poleOrd k) ?_) ?_
    · refine (natDegree_mul_le).trans ?_
      refine add_le_add ?_ ?_
      · refine (natDegree_mul_le).trans ?_
        have h1 : (C (if h : j < conf.poleOrd i then (r i ⟨j, h⟩).coeff 0 else 0)).natDegree = 0 := natDegree_C _
        rw [h1, zero_add, natDegree_pow, natDegree_X_sub_C, mul_one]
      · refine (natDegree_prod_le _ _).trans ?_
        refine Finset.sum_le_sum fun k _ => ?_
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    · rw [← Finset.add_sum_erase _ _ hi]
      exact_mod_cast (by omega : j + ∑ k ∈ conf.pts.erase i, conf.poleOrd k <
        conf.poleOrd i + ∑ k ∈ conf.pts.erase i, conf.poleOrd k)
  have hmon := Conf.den_monic (K := ℚ_[p]) conf
  have hq2 : conf.poly (K := ℚ_[p]) (X ^ d) = q := by
    rw [Conf.poly_apply]
    exact (div_modByMonic_unique q S hmon ⟨by rw [hq, hden]; ring, hdeg⟩).1
  rw [hq2, hq, hden]

end PFD

section PFDRat

lemma Rq_eq (conf : Conf) :
    Rq p conf = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Conf.num (K := ℚ_[p]) conf) /
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Conf.den (K := ℚ_[p]) conf) := by
  unfold Rq Conf.num Conf.den
  rw [map_prod, map_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hne : (RatFunc.X - RatFunc.C (b : ℚ_[p]) : RatFunc ℚ_[p]) ≠ 0 := XsubC_ne _
  rw [map_pow, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hne]
  congr 1
  omega

lemma pfd_rat (conf : Conf) (d : ℕ) :
    ∃ r : ℤ → ℕ → ℚ_[p],
      Rq p conf * RatFunc.X ^ d =
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (conf.poly (K := ℚ_[p]) (X ^ d)) +
          ∑ b ∈ conf.pts, ∑ t ∈ Finset.range (conf.poleOrd b), r b t • pp (b : ℚ_[p]) t := by
  obtain ⟨r, hr⟩ := pfd_poly (p := p) conf d
  refine ⟨fun b t => r b (conf.poleOrd b - 1 - t), ?_⟩
  have hden : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Conf.den (K := ℚ_[p]) conf) ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    exact (Conf.den_monic (K := ℚ_[p]) conf).ne_zero
  have hX : (RatFunc.X : RatFunc ℚ_[p]) ^ d = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ d) := by
    rw [map_pow, RatFunc.algebraMap_X]
  have h1 := congrArg (algebraMap ℚ_[p][X] (RatFunc ℚ_[p])) hr
  rw [map_mul, map_add, map_mul] at h1
  rw [Rq_eq, hX, div_mul_eq_mul_div, div_eq_iff hden, mul_comm (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) conf.num), h1, add_mul]
  congr 1
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_sum, Finset.sum_mul]
  have hD : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Conf.den (K := ℚ_[p]) conf) =
      (RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ conf.poleOrd b *
        ∏ k ∈ conf.pts.erase b, (RatFunc.X - RatFunc.C (k : ℚ_[p])) ^ conf.poleOrd k := by
    unfold Conf.den
    rw [← Finset.mul_prod_erase _ _ hb, map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      map_prod]
    simp [map_pow, Conf.poleOrd]
  have hne : (RatFunc.X - RatFunc.C (b : ℚ_[p]) : RatFunc ℚ_[p]) ≠ 0 := XsubC_ne _
  rw [← Finset.sum_range_reflect (fun t => (r b (conf.poleOrd b - 1 - t)) • pp (b : ℚ_[p]) t * _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : conf.poleOrd b - 1 - (conf.poleOrd b - 1 - j) = j := by omega
  rw [e, hD]
  have hpp : pp (b : ℚ_[p]) (conf.poleOrd b - 1 - j) * (RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ conf.poleOrd b =
      (RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ j := by
    unfold pp
    have hx : (RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ conf.poleOrd b =
        (RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ (conf.poleOrd b - 1 - j + 1) *
          (RatFunc.X - RatFunc.C (b : ℚ_[p])) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [hx, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  simp only [map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_prod]
  rw [RatFunc.smul_eq_C_mul]
  linear_combination (-(RatFunc.C (r b j) * ∏ k ∈ conf.pts.erase b,
    (RatFunc.X - RatFunc.C (k : ℚ_[p])) ^ conf.poleOrd k)) * hpp

end PFDRat

end Bridge


section Assembly
open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence
variable {p : ℕ} [hp : Fact p.Prime] {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]}
  {K : Type*} [Field K] [Algebra ℚ_[p] K] {Z : ℤ_[p] → ℕ → K}

lemma cc_Rq (conf : Conf) (d : ℕ) {q : ℚ_[p][X]} {r : ℤ → ℕ → ℚ_[p]}
    (hr : Rq p conf * RatFunc.X ^ d =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q +
        ∑ b ∈ conf.pts, ∑ t ∈ Finset.range (conf.poleOrd b), r b t • pp (b : ℚ_[p]) t)
    {a : ℤ} (ha : a ∈ conf.pts) {t : ℕ} (ht : t < conf.poleOrd a) :
    cc (a : ℚ_[p]) t (Rq p conf * RatFunc.X ^ d) = r a t := by
  rw [hr, map_add, cc_of_reg (regAt_algebraMap_poly _ q), zero_add, map_sum,
    Finset.sum_eq_single a]
  · rw [map_sum, Finset.sum_eq_single t]
    · rw [map_smul, cc_pp_self, if_pos rfl, smul_eq_mul, mul_one]
    · intro t' _ hne
      rw [map_smul, cc_pp_self, if_neg (Ne.symm hne), smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 ht) h
  · intro b _ hba
    rw [map_sum]
    refine Finset.sum_eq_zero fun t' _ => ?_
    have : (a : ℚ_[p]) ≠ (b : ℚ_[p]) := by exact_mod_cast hba.symm
    rw [map_smul, cc_pp_other this, smul_zero]
  · intro h; exact absurd ha h

/-- **`Λ_B` on the weight times a monomial**: the polynomial part plus the principal parts, each at the
construction's pole coefficient. -/
lemma LamB_Rq {M : ℕ} (hSig : SigmaOK p Sigma M) (L : Level1Fun p v hv Sigma K Z 1)
    {z : ℚ_[p]} (hz : z ≠ 0) (hz1 : z ≠ 1) (J : ℕ) (hvz : (v : ℚ_[p]) = z ^ p) (X' : ℕ → K)
    (hanc : ∀ j, LamB L z J (pp (((-1 : ℤ)) : ℚ_[p]) j) =
      jetWeight J (Omega.twist (cz K z) X') (cz K z) (-1) 0 j)
    (conf : Conf) (hS : conf.StartOK 0)
    (hM : ∀ b ∈ conf.pts, 0 < conf.poleOrd b → -(M : ℤ) ≤ b ∧ b ≤ -1) (d : ℕ) :
    LamB L z J (Rq p conf * RatFunc.X ^ d) =
      Gm K z J (conf.poly (K := ℚ_[p]) (X ^ d)) +
        ∑ b ∈ conf.pts, ∑ t ∈ Finset.range (conf.poleOrd b),
          jetWeight J (Omega.twist (cz K z) X') (cz K z) b (conf.win b) t *
            algebraMap ℚ_[p] K (cc (b : ℚ_[p]) t (Rq p conf * RatFunc.X ^ d)) := by
  obtain ⟨r, hr⟩ := pfd_rat (p := p) conf d
  conv_lhs => rw [hr]
  rw [map_add, LamB_poly hSig L hz1 J hvz, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  obtain ⟨hMb1, hMb2⟩ := hM b hb (by omega)
  rw [map_smul, cc_Rq conf d hr hb ht', Algebra.smul_def, mul_comm]
  congr 1
  have hn := LamB_pp_eq hSig L hz J hvz X' hanc (-1 - b).toNat (by omega) t
  have e1 : (-1 - ((-1 - b).toNat : ℤ)) = b := by omega
  rw [e1] at hn
  have e2 : conf.win b = (-1 - b).toNat := by
    rw [hS.1 b]; simp
  rw [e2]
  exact hn


lemma num_map (conf : Conf) :
    Conf.num (K := K) conf = (Conf.num (K := ℚ_[p]) conf).map (algebraMap ℚ_[p] K) := by
  unfold Conf.num
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp

lemma den_map (conf : Conf) :
    Conf.den (K := K) conf = (Conf.den (K := ℚ_[p]) conf).map (algebraMap ℚ_[p] K) := by
  unfold Conf.den
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp

lemma poly_map (conf : Conf) (d : ℕ) :
    conf.poly (K := K) (X ^ d) = (conf.poly (K := ℚ_[p]) (X ^ d)).map (algebraMap ℚ_[p] K) := by
  rw [Conf.poly_apply, Conf.poly_apply, Polynomial.map_divByMonic _ (Conf.den_monic (K := ℚ_[p]) conf),
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, num_map (p := p) (K := K), den_map (p := p) (K := K)]

/-- the construction's form on a monomial, read off the Laurent coefficients of `R x^d`. -/
lemma fullForm_monomial (conf : Conf) (J : ℕ) (z : ℚ_[p]) (X' : ℕ → K) (d : ℕ) :
    fullForm conf J (Omega.twist (cz K z) X') (cz K z)
        (infForm (InfKind.twisted (algebraMap ℚ_[p] K z)) J 0 conf) (X ^ d) =
      Gm K z J (conf.poly (K := ℚ_[p]) (X ^ d)) +
        ∑ b ∈ conf.pts, ∑ t ∈ Finset.range (conf.poleOrd b),
          jetWeight J (Omega.twist (cz K z) X') (cz K z) b (conf.win b) t *
            algebraMap ℚ_[p] K (cc (b : ℚ_[p]) t (Rq p conf * RatFunc.X ^ d)) := by
  unfold fullForm
  rw [LinearMap.add_apply]
  rw [add_comm]
  congr 1
  · -- the polynomial part
    unfold infForm
    rw [LinearMap.comp_apply, poly_map (p := p) (K := K), Gm_eq]
    simp only [InfKind.functional, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [derivative_pow_apply]
    simp
  · -- the point forms
    unfold PolyForm.ofGerms pointFormG
    rw [LinearMap.comp_apply, formG_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    have : polyGerms ((X : K[X]) ^ d) a = jetGerm ((a : ℤ) : K) ((X : K[X]) ^ d) := rfl
    rw [this]
    exact readJet_eq conf J _ _ a ha d


lemma polyForm_ext (f g : PolyForm K) (h : ∀ d : ℕ, f ((X : K[X]) ^ d) = g ((X : K[X]) ^ d)) : f = g := by
  rw [← Lc_eq_of_X_pow f, ← Lc_eq_of_X_pow g]
  congr 1
  funext d; exact h d

/-- **The frame-B sum equals the construction's global form, given the anchor** (the constant relation of
`Λ'` with the global constants on the pole at `-1`; see `exists_frameB_model`). -/
theorem sum_eq_fullForm_of_anchor {M : ℕ} (hSig : SigmaOK p Sigma M)
    (L : Level1Fun p v hv Sigma K Z 1) {z : ℚ_[p]} (hz : z ≠ 0) (hz1 : z ≠ 1) (J : ℕ)
    (hvz : (v : ℚ_[p]) = z ^ p) (X' : ℕ → K)
    (hanc : ∀ j, LamB L z J (pp (((-1 : ℤ)) : ℚ_[p]) j) =
      jetWeight J (Omega.twist (cz K z) X') (cz K z) (-1) 0 j)
    (conf : Conf) (hS : conf.StartOK 0)
    (hM : ∀ b ∈ conf.pts, 0 < conf.poleOrd b → -(M : ℤ) ≤ b ∧ b ≤ -1) :
    ∑ k ∈ Finset.range p, distClassForm p k z J (classSub p k (Rq p conf)) L =
      fullForm conf J (Omega.twist (cz K z) X') (cz K z)
        (infForm (InfKind.twisted (algebraMap ℚ_[p] K z)) J 0 conf) := by
  refine polyForm_ext _ _ fun d => ?_
  rw [fullForm_monomial conf J z X' d, ← LamB_Rq hSig L hz hz1 J hvz X' hanc conf hS hM d]
  have hX : ((X : K[X]) ^ d) = ((X : ℚ_[p][X]) ^ d).map (algebraMap ℚ_[p] K) := by simp
  rw [LinearMap.sum_apply, hX]
  unfold LamB
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [distClassForm_map, distClassFormQ_eq_R]
  congr 2
  rw [map_pow, RatFunc.algebraMap_X]


section Existence

/-- the pole `-1` in the class `k < p - 1` is not on the disc: regular. -/
lemma classSub_pp_reg {k : ℕ} (hk : k + 1 < p) (j J : ℕ) :
    ratD^[J] (classSub p k (pp (((-1 : ℤ)) : ℚ_[p]) j)) ∈ RegZ p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := p_ne_zero' p
  have h0 : classSub p k (pp (((-1 : ℤ)) : ℚ_[p]) 0) ∈ DomS (∅ : Finset ℤ_[p]) := by
    rw [classSub_pp]
    refine (DomS _).mul_mem (by rw [← RatFunc.algebraMap_eq_C]; exact (DomS _).algebraMap_mem _) ?_
    intro x hx
    by_cases hxb : (x : ℚ_[p]) = (((-1 : ℤ) : ℚ_[p]) - k) / p
    · exfalso
      have h3 : (p : ℤ_[p]) * x = ((-1 - k : ℤ) : ℤ_[p]) := by
        apply Subtype.ext
        push_cast
        have : (p : ℚ_[p]) * (x : ℚ_[p]) = ((-1 : ℤ) : ℚ_[p]) - k := by rw [hxb]; field_simp
        simpa using this
      have h4 : (p : ℤ_[p]) ∣ (((k : ℤ) + 1 : ℤ) : ℤ_[p]) := by
        refine ⟨-x, ?_⟩
        have : (((k : ℤ) + 1 : ℤ) : ℤ_[p]) = -(((-1 - k : ℤ)) : ℤ_[p]) := by push_cast; ring
        rw [this, ← h3]; ring
      rw [fb_p_dvd_iff, map_intCast] at h4
      have h5 : ((p : ℕ) : ℤ) ∣ (k : ℤ) + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
      have := Int.le_of_dvd (by omega) h5
      omega
    · exact pp_reg (fun h => hxb h.symm) 0
  have hj : classSub p k (pp (((-1 : ℤ)) : ℚ_[p]) j) ∈ DomS (∅ : Finset ℤ_[p]) := by
    have : pp (((-1 : ℤ)) : ℚ_[p]) j = (pp (((-1 : ℤ)) : ℚ_[p]) 0) ^ (j + 1) := by
      unfold pp; rw [zero_add, pow_one, inv_pow]
    rw [this, map_pow]
    exact (DomS _).pow_mem h0 _
  have := DomS_iter hj J
  exact fun x => this x (Finset.notMem_empty x)

open Classical in
variable (v) (hv) in
/-- the contribution of the regular classes `k < p - 1` to `Λ_B (x+1)^{-(j+1)}`; independent of the
constants `Z` (the measure `μ_v` on functions regular on `ℤ_p`). -/
noncomputable def Rreg (z : ℚ_[p]) (J j : ℕ) : K :=
  ∑ k ∈ Finset.range (p - 1), (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k) •
    ((if h : ratD^[J] (classSub p k (pp (((-1 : ℤ)) : ℚ_[p]) j)) ∈ RegZ p then
      muReg v hv ⟨_, h⟩ else 0) • (1 : K))

/-- the coefficient of `Z 1 (j + J)` in `Λ_B (x+1)^{-(j+1)}`. -/
noncomputable def cAnch (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) (J j : ℕ) : ℚ_[p] :=
  ((p : ℚ_[p]) ^ J)⁻¹ * z ^ (p - 1) * (((p : ℚ_[p]) ^ (j + 1))⁻¹ * nuQ J j)


lemma classSub_last (j : ℕ) :
    classSub p (p - 1) (pp (((-1 : ℤ)) : ℚ_[p]) j) =
      RatFunc.C (((p : ℚ_[p]) ^ (j + 1))⁻¹) * pp (((-1 : ℤ)) : ℚ_[p]) j := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := p_ne_zero' p
  have hn : ((p - 1 : ℕ) : ℚ_[p]) = (p : ℚ_[p]) - 1 := by
    rw [Nat.cast_sub hp.out.pos]; simp
  unfold classSub pp
  rw [map_inv₀, map_pow, map_sub, subAlg_X, subAlg_C, hn]
  have h1 : (RatFunc.C (p : ℚ_[p]) : RatFunc ℚ_[p]) ≠ 0 := by
    rw [← RatFunc.algebraMap_eq_C]; exact (_root_.map_ne_zero _).2 hp0
  have e : (RatFunc.C ((p : ℚ_[p]) - 1) + RatFunc.C (p : ℚ_[p]) * RatFunc.X - RatFunc.C (((-1 : ℤ)) : ℚ_[p]) :
      RatFunc ℚ_[p]) = RatFunc.C (p : ℚ_[p]) * (RatFunc.X - RatFunc.C (((-1 : ℤ)) : ℚ_[p])) := by
    simp only [map_sub, map_one, Int.cast_neg, Int.cast_one, map_neg]
    ring
  rw [e, mul_pow, mul_inv, map_inv₀, map_pow]

lemma LamB_pp_one (L : Level1Fun p v hv Sigma K Z 1) (h1 : (1 : ℤ_[p]) ∈ Sigma) (z : ℚ_[p])
    (J j : ℕ) :
    LamB L z J (pp (((-1 : ℤ)) : ℚ_[p]) j) =
      cAnch p z J j • Z 1 (j + J) + Rreg v hv z J j := by
  classical
  have hrange : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert]; have := hp.out.pos; omega
  unfold LamB
  rw [LinearMap.sum_apply, hrange, Finset.sum_insert Finset.notMem_range_self]
  congr 1
  · show (((p : ℚ_[p]) ^ J)⁻¹ * z ^ (p - 1)) • L.jet J (classSub p (p - 1) _) = _
    rw [L.jet_apply, classSub_last, ← RatFunc.smul_eq_C_mul, ← ratDJ_apply, map_smul, ratDJ_apply,
      ratD_iter_pp', map_smul, map_smul]
    have this : L.toLin (pp (((-1 : ℤ)) : ℚ_[p]) (j + J)) = Z 1 (j + J) := by
      have := L.on_pp 1 h1 (j + J)
      simpa using this
    rw [this, smul_smul, smul_smul, cAnch]
    congr 1
    ring
  · unfold Rreg
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k + 1 < p := by have := Finset.mem_range.1 hk; have := hp.out.pos; omega
    have hreg := classSub_pp_reg hk' j J
    show (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k) • L.jet J (classSub p k _) = _
    rw [L.jet_apply, L.on_reg _ hreg, dif_pos hreg]

end Existence

section Build

/-- the lattice constants `ζ n m = Z (n+1) m`, from the anchor `A m = Z 1 m` by the chain relation. -/
noncomputable def zetaSeq (vK : K) (A : ℕ → K) : ℕ → ℕ → K
  | 0, m => A m
  | n + 1, m => vK⁻¹ * (zetaSeq vK A n m - ((((n + 1 : ℕ) : K)) ^ (m + 1))⁻¹)

/-- the constants `Z σ m` of the model: `ζ (σ - 1)` at the natural numbers `σ ≥ 1`. -/
noncomputable def ZOf (v : ℤ_[p]) (A : ℕ → K) : ℤ_[p] → ℕ → K :=
  fun σ m => zetaSeq (algebraMap ℚ_[p] K (v : ℚ_[p])) A (Function.invFun (Nat.cast : ℕ → ℤ_[p]) σ - 1) m

lemma ZOf_nat (v : ℤ_[p]) (A : ℕ → K) (n m : ℕ) :
    ZOf v A (n : ℤ_[p]) m = zetaSeq (algebraMap ℚ_[p] K (v : ℚ_[p])) A (n - 1) m := by
  unfold ZOf
  rw [Function.leftInverse_invFun Nat.cast_injective n]

open Classical in
/-- the near-pole set `{1, …, N}`. -/
noncomputable def SigmaN (p : ℕ) [Fact p.Prime] (N : ℕ) : Finset ℤ_[p] :=
  (Finset.Icc 1 N).image (Nat.cast : ℕ → ℤ_[p])

lemma chain_ZOf (v : ℤ_[p]) (hv0 : (v : ℚ_[p]) ≠ 0) (A : ℕ → K) (N : ℕ) :
    Chain v (SigmaN p N) (ZOf v A) (1 : K) := by
  classical
  intro σ hσ hσ1 hne j
  unfold SigmaN at hσ hσ1
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hσ
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 hσ1
  have hab : a = b + 1 := by
    apply Nat.cast_injective (R := ℤ_[p])
    rw [Nat.cast_add, Nat.cast_one, hb']; ring
  have hb1 := (Finset.mem_Icc.1 hb).1
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  subst hab
  rw [← hb', ZOf_nat, ZOf_nat]
  have hvK : algebraMap ℚ_[p] K (v : ℚ_[p]) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).2 hv0
  simp only [Nat.add_sub_cancel, zetaSeq]
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  have e : (((n + 1 + 1 : ℕ) : ℤ_[p]) : ℚ_[p]) - 1 = ((n + 1 : ℕ) : ℚ_[p]) := by push_cast; ring
  rw [e, mul_inv_cancel_left₀ hvK]
  simp [map_inv₀, map_pow]

end Build


lemma nuQ_ne_zero (J j : ℕ) : nuQ (p := p) J j ≠ 0 := by
  unfold nuQ
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  have : (((j + i : ℕ) : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + i)
  exact neg_ne_zero.2 this

lemma cAnch_ne_zero {z : ℚ_[p]} (hz : z ≠ 0) (J j : ℕ) : cAnch p z J j ≠ 0 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := p_ne_zero' p
  unfold cAnch
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hp0)) (pow_ne_zero _ hz))
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hp0)) (nuQ_ne_zero J j))

end Assembly

section Exposed
open scoped Classical
open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]

/-- `M`: the largest `|b|` over the points of `conf` (the near-pole set is built from it). -/
def frameBound (conf : Conf) : ℕ := conf.pts.sup Int.natAbs

/-- **The near-pole set `Σ = {1, …, M/p + 1}`** of the frame-B model of `conf`. -/
noncomputable def frameSigma (p : ℕ) [Fact p.Prime] (conf : Conf) : Finset ℤ_[p] :=
  SigmaN p (frameBound conf / p + 1)

lemma frameSigma_ok (conf : Conf) : SigmaOK p (frameSigma p conf) (frameBound conf) := by
  intro m hm1 hm2
  exact Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨hm1, hm2⟩, rfl⟩

lemma one_mem_frameSigma (conf : Conf) : (1 : ℤ_[p]) ∈ frameSigma p conf :=
  Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_left 1 _⟩, by simp⟩

/-- the global constants on the pole at `-1`: `target j = jetWeight J (twist (z^a X'_s)) (z^k) (-1) 0 j`. -/
noncomputable def frameTarget (z : ℚ_[p]) (J : ℕ) (X' : ℕ → K) : ℕ → K :=
  fun j => jetWeight J (Omega.twist (cz K z) X') (cz K z) (-1) 0 j

/-- **The anchor sequence** `A m = Z 1 m`: `A (j + J) = cAnch⁻¹ (target j − Rreg j)` (relation (4.1) of the spec
solved for the constant on the pole `-1`), `0` below `J`. -/
noncomputable def frameA (v : ℤ_[p]) (hv : IsUnit (1 - v)) (z : ℚ_[p]) (J : ℕ) (X' : ℕ → K) : ℕ → K :=
  fun m => if J ≤ m then (algebraMap ℚ_[p] K (cAnch p z J (m - J)))⁻¹ *
    (frameTarget z J X' (m - J) - Rreg v hv z J (m - J)) else 0

/-- **The constants `Z`** of the frame-B model: `Z (n+1) m = ζ n m`, the chain from the anchor `Z 1 = frameA`. -/
noncomputable def frameZ (v : ℤ_[p]) (hv : IsUnit (1 - v)) (z : ℚ_[p]) (J : ℕ) (X' : ℕ → K) :
    ℤ_[p] → ℕ → K :=
  ZOf v (frameA v hv z J X')

/-- **The level-1 functional `Λ'`** of the frame-B model of `conf`. -/
noncomputable def frameL (v : ℤ_[p]) (hv : IsUnit (1 - v)) (z : ℚ_[p]) (hv0 : (v : ℚ_[p]) ≠ 0) (J : ℕ)
    (X' : ℕ → K) (conf : Conf) : Level1Fun p v hv (frameSigma p conf) K (frameZ v hv z J X') 1 :=
  Level1Fun.build (hv := hv) (chain_ZOf v hv0 (frameA v hv z J X') (frameBound conf / p + 1))

/-- `Z 1 = frameA`. -/
lemma frameZ_one (v : ℤ_[p]) (hv : IsUnit (1 - v)) (z : ℚ_[p]) (J : ℕ) (X' : ℕ → K) (m : ℕ) :
    frameZ v hv z J X' 1 m = frameA v hv z J X' m := by
  have := ZOf_nat (K := K) v (frameA v hv z J X') 1 m
  simpa [frameZ, zetaSeq] using this

/-- **The anchor relation (spec (4.1))**: `cAnch · Z 1 (j + J) + Rreg = target j`, i.e. the constants of `Λ'`
on the pole `-1` reproduce the global constants. -/
theorem frameZ_anchor (v : ℤ_[p]) (hv : IsUnit (1 - v)) {z : ℚ_[p]} (hz : z ≠ 0) (J : ℕ) (X' : ℕ → K)
    (j : ℕ) :
    cAnch p z J j • frameZ v hv z J X' 1 (j + J) + Rreg v hv z J j = frameTarget z J X' j := by
  rw [frameZ_one]
  simp only [frameA, Nat.le_add_left, if_true, Nat.add_sub_cancel]
  have hc : algebraMap ℚ_[p] K (cAnch p z J j) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).2 (cAnch_ne_zero hz J j)
  rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  ring

/-- the anchor for `Λ_B` on the pole at `-1`: `LamB L (x+1)^{-(j+1)} = target j`. -/
theorem frameL_anchor (v : ℤ_[p]) (hv : IsUnit (1 - v)) {z : ℚ_[p]} (hz : z ≠ 0)
    (hv0 : (v : ℚ_[p]) ≠ 0) (J : ℕ) (X' : ℕ → K) (conf : Conf) (j : ℕ) :
    LamB (frameL v hv z hv0 J X' conf) z J (pp (((-1 : ℤ)) : ℚ_[p]) j) = frameTarget z J X' j := by
  rw [LamB_pp_one _ (one_mem_frameSigma conf) z J j]
  exact frameZ_anchor v hv hz J X' j

lemma z_ne_one_of_isUnit {v : ℤ_[p]} (hv : IsUnit (1 - v)) {z : ℚ_[p]} (hvz : (v : ℚ_[p]) = z ^ p) :
    z ≠ 1 := by
  rintro rfl
  have : v = 1 := by
    apply Subtype.ext
    simpa using hvz
  rw [this, sub_self] at hv
  exact not_isUnit_zero hv

end Exposed

section Final
open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence

/-- **The frame-B model exists and reproduces the construction (Theorem D, frame B, `r = 0`, start `0`).**
For every twist `z ≠ 0` with `v = z^p`, `1 - v` a unit, every jet order `J`, every family of free constants
`X' s ∈ K` and every configuration with all poles left of the start `0` (`Conf.StartOK 0`, the (RS)
invariant), there are a near-pole set `Σ` (`frameSigma`), constants `Z` (`frameZ`) and a level-1 functional `Λ'`
(`frameL`) such that the sum over the `p` classes of the frame-B class forms `ℒ_{k₀}` (`distClassForm`,
`R_k = R(k + pY)`) is exactly the construction's global form `fullForm` (the one-sided twisted sum from
`k₀ = 0`, polynomial part `ℒ_∞ = infForm (twisted z)`), as `K`-linear forms on `K[X]`.  The general start is
`distClassForm_sum_start`. -/
theorem distClassForm_sum (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
    (v : ℤ_[p]) (hv : IsUnit (1 - v)) {z : ℚ_[p]} (hz : z ≠ 0) (hvz : (v : ℚ_[p]) = z ^ p)
    (J : ℕ) (X' : ℕ → K) (conf : Conf) (hS : conf.StartOK 0) :
    ∃ (Sigma : Finset ℤ_[p]) (Z : ℤ_[p] → ℕ → K) (L : Level1Fun p v hv Sigma K Z 1),
      ∑ k ∈ Finset.range p, distClassForm p k z J (classSub p k (Rq p conf)) L =
        fullForm conf J (Omega.twist (cz K z) X') (cz K z)
          (infForm (InfKind.twisted (algebraMap ℚ_[p] K z)) J 0 conf) := by
  classical
  have hz1 : z ≠ 1 := z_ne_one_of_isUnit hv hvz
  have hv0 : (v : ℚ_[p]) ≠ 0 := by rw [hvz]; exact pow_ne_zero _ hz
  have hM : ∀ b ∈ conf.pts, 0 < conf.poleOrd b → -(frameBound conf : ℤ) ≤ b ∧ b ≤ -1 := by
    intro b hb hpos
    have hord : conf.ord b < 0 := by
      unfold Conf.poleOrd at hpos; omega
    have hneg := hS.2 b hb hord
    have : b.natAbs ≤ frameBound conf := Finset.le_sup (f := Int.natAbs) hb
    omega
  exact ⟨frameSigma p conf, frameZ v hv z J X', frameL v hv z hv0 J X' conf,
    sum_eq_fullForm_of_anchor (frameSigma_ok conf) _ hz hz1 J hvz X'
      (frameL_anchor v hv hz hv0 J X' conf) conf hS hM⟩

/-- `conf` has start `k₀` iff its translate has start `0`. -/
lemma Conf.startOK_shift (conf : Conf) (k₀ : ℤ) : conf.StartOK k₀ ↔ (conf.shift k₀).StartOK 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun a ha hneg => ?_⟩
    · show conf.win (a + k₀) = ((0 : ℤ) - 1 - a).toNat
      rw [h1]; congr 1; omega
    · have := h2 (a + k₀) (Conf.mem_shift_pts.1 ha) hneg
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun a ha hneg => ?_⟩
    · have e : conf.win (a - k₀ + k₀) = ((0 : ℤ) - 1 - (a - k₀)).toNat := h1 (a - k₀)
      rw [sub_add_cancel] at e
      rw [e]; congr 1; omega
    · have := h2 (a - k₀) (Conf.mem_shift_pts.2 (by rwa [sub_add_cancel]))
        (by show conf.ord (a - k₀ + k₀) < 0; rwa [sub_add_cancel])
      omega

/-- **The frame-B class form of class `k` of `conf` with start `k₀ ∈ ℤ`**: `z ^ k₀ · ℒ_k` of the translated
configuration, applied to `g(· + k₀)` (the classes `k₀ + k + pY`; for `k₀ : ℕ` this is
`distClassForm p (k₀ + k) z J (classSub p (k₀ + k) (Rq p conf)) L`). -/
noncomputable def distClassFormStart (p : ℕ) [Fact p.Prime] {v : ℤ_[p]} {hv : IsUnit (1 - v)}
    {Sigma : Finset ℤ_[p]} {K : Type*} [Field K] [Algebra ℚ_[p] K] {Z : ℤ_[p] → ℕ → K}
    (conf : Conf) (k₀ : ℤ) (z : ℚ_[p]) (J : ℕ) (L : Level1Fun p v hv Sigma K Z 1) (k : ℕ) : PolyForm K :=
  (algebraMap ℚ_[p] K z) ^ k₀ •
    (distClassForm p k z J (classSub p k (Rq p (conf.shift k₀))) L ∘ₗ taylor (k₀ : K))

/-- **Theorem D, frame B, for every start `k₀ ∈ ℤ`.**  With `conf.StartOK k₀` (all poles left of the start
`k₀`), the sum over the `p` classes of `distClassFormStart` is exactly the construction's global form with
start `k₀` (`infForm … J k₀ conf`).  Proved from `distClassForm_sum` (start `0`, applied to the translated
configuration) and the translation lemma `fullForm_twist_shift`. -/
theorem distClassForm_sum_start (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
    (v : ℤ_[p]) (hv : IsUnit (1 - v)) {z : ℚ_[p]} (hz : z ≠ 0) (hvz : (v : ℚ_[p]) = z ^ p)
    (J : ℕ) (X' : ℕ → K) (conf : Conf) (k₀ : ℤ) (hS : conf.StartOK k₀) :
    ∃ (Sigma : Finset ℤ_[p]) (Z : ℤ_[p] → ℕ → K) (L : Level1Fun p v hv Sigma K Z 1),
      ∑ k ∈ Finset.range p, distClassFormStart p conf k₀ z J L k =
        fullForm conf J (Omega.twist (cz K z) X') (cz K z)
          (infForm (InfKind.twisted (algebraMap ℚ_[p] K z)) J k₀ conf) := by
  obtain ⟨Sigma, Z, L, hL⟩ := distClassForm_sum p v hv hz hvz J X' (conf.shift k₀)
    ((Conf.startOK_shift conf k₀).1 hS)
  refine ⟨Sigma, Z, L, ?_⟩
  refine LinearMap.ext fun g => ?_
  have hz' : algebraMap ℚ_[p] K z ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).2 hz
  have hc : ∀ a, cz K z (a + k₀) = (algebraMap ℚ_[p] K z) ^ k₀ * cz K z a := by
    intro a
    unfold cz
    rw [zpow_add₀ hz', mul_comm]
  rw [fullForm_twist_shift conf J X' (cz K z) (algebraMap ℚ_[p] K z) k₀ hc g]
  have := congrArg (fun F => F (taylor (k₀ : K) g)) hL
  simp only [LinearMap.sum_apply] at this
  simp only [LinearMap.sum_apply, distClassFormStart, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul]
  rw [← Finset.mul_sum, this]

end Final

section NatStart
open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence
variable {p : ℕ} [hp : Fact p.Prime]

lemma classSub_add (k₀ k : ℕ) (f : RatFunc ℚ_[p]) :
    classSub p (k₀ + k) f = classSub p k (RatFunc.laurent (k₀ : ℚ_[p]) f) := by
  have : (classSub p k).comp (RatFunc.laurent (k₀ : ℚ_[p])) = classSub p (k₀ + k) := by
    apply ratfunc_algHom_ext
    simp [classSub, subAlg_X, subAlg_C, RatFunc.laurent_X]
    ring
  exact (DFunLike.congr_fun this f).symm

lemma Rq_shift (conf : Conf) (k₀ : ℤ) :
    Rq p (conf.shift k₀) = RatFunc.laurent ((k₀ : ℤ) : ℚ_[p]) (Rq p conf) := by
  unfold Rq
  rw [Conf.prod_shift_pts, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [map_zpow₀, map_sub, RatFunc.laurent_X, RatFunc.laurent_C]
  show (RatFunc.X - RatFunc.C (((b - k₀ : ℤ)) : ℚ_[p])) ^ conf.ord (b - k₀ + k₀) = _
  rw [sub_add_cancel]
  congr 1
  push_cast
  rw [map_sub]
  ring

/-- **For a natural start `k₀` the translated class form is the frame-B class form of the class `k₀ + k`
of `conf` itself**: `distClassForm p (k₀ + k) z J (classSub p (k₀ + k) (Rq p conf)) L`. -/
theorem distClassFormStart_nat {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]}
    {K : Type*} [Field K] [Algebra ℚ_[p] K] {Z : ℤ_[p] → ℕ → K}
    (conf : Conf) (k₀ k : ℕ) (z : ℚ_[p]) (J : ℕ) (L : Level1Fun p v hv Sigma K Z 1) :
    distClassFormStart p conf (k₀ : ℤ) z J L k =
      distClassForm p (k₀ + k) z J (classSub p (k₀ + k) (Rq p conf)) L := by
  refine polyForm_ext _ _ fun d => ?_
  have hX : ((X : K[X]) ^ d) = ((X : ℚ_[p][X]) ^ d).map (algebraMap ℚ_[p] K) := by simp
  have hT : taylor (((k₀ : ℤ) : K)) ((X : K[X]) ^ d) =
      (taylor (k₀ : ℚ_[p]) ((X : ℚ_[p][X]) ^ d)).map (algebraMap ℚ_[p] K) := by
    rw [Polynomial.map_taylor, Polynomial.map_pow, Polynomial.map_X]
    simp
  simp only [distClassFormStart, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
  rw [hT, hX, distClassForm_map, distClassForm_map, distClassFormQ_apply, distClassFormQ_apply]
  have key : classSub p k (Rq p (conf.shift (k₀ : ℤ))) *
      classSub p k (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (taylor (k₀ : ℚ_[p]) ((X : ℚ_[p][X]) ^ d))) =
      classSub p (k₀ + k) (Rq p conf) *
        classSub p (k₀ + k) (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((X : ℚ_[p][X]) ^ d)) := by
    simp only [classSub_add]
    rw [Rq_shift, Int.cast_natCast, RatFunc.laurent_algebraMap]
  rw [key, Algebra.smul_def, Algebra.smul_def]
  have hs : (algebraMap ℚ_[p] K z) ^ (k₀ : ℤ) *
      algebraMap ℚ_[p] K (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k) =
      algebraMap ℚ_[p] K (((p : ℚ_[p]) ^ J)⁻¹ * z ^ (k₀ + k)) := by
    simp only [map_mul, map_pow, zpow_natCast, pow_add]
    ring
  rw [← mul_assoc, hs]

end NatStart

end CatalanCore.Uniform.Content.Generic.UR
