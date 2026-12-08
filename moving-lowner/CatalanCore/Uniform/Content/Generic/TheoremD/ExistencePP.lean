module

public import CatalanCore.Uniform.Content.Generic.TheoremD.Existence

@[expose] public section

/-!
# Theorem D existence, layer PP: principal parts at a finite set of points of `ℤ_p`

`cc a j f` is the coefficient of `(X - a)^{-(j+1)}` in the expansion of `f` at `a`; `pp a j` the
corresponding principal-part basis element; `DomS A` the rational functions whose only poles on `ℤ_p`
lie in `A`; `decomp` splits `f ∈ DomS A` into a pole-free part and principal parts;
`lam0`/`exists_ext`/`contig_core` build the level-1 contiguity functional (Proposition E(I), `r = 0`).
-/

open Polynomial RatFunc
open scoped LaurentSeries
namespace CatalanCore.Uniform.Content.Generic.TheoremD.Existence
section General
variable {K : Type*} [Field K]

def RegAt (a : K) (f : RatFunc K) : Prop := (denom f).eval a ≠ 0

noncomputable def regAtS (a : K) : Subalgebra K (RatFunc K) where
  carrier := {f | RegAt a f}
  mul_mem' := by
    intro f g hf hg h
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (denom_mul_dvd f g) h
    rw [Polynomial.eval_mul] at h2
    exact (mul_eq_zero.1 h2).elim hf hg
  add_mem' := by
    intro f g hf hg h
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (denom_add_dvd f g) h
    rw [Polynomial.eval_mul] at h2
    exact (mul_eq_zero.1 h2).elim hf hg
  one_mem' := by intro h; simp [denom_one] at h
  zero_mem' := by intro h; simp at h
  algebraMap_mem' := by intro c h; simp [RatFunc.algebraMap_eq_C, denom_C] at h

lemma mem_regAtS {a : K} {f : RatFunc K} : f ∈ regAtS a ↔ RegAt a f := Iff.rfl

lemma eval_eq' (a : K) (f : RatFunc K) :
    RatFunc.eval (RingHom.id K) a f = (num f).eval a / (denom f).eval a := by
  simp [RatFunc.eval, Polynomial.eval₂_id]

lemma regular_expansion (a : K) (f : RatFunc K) (hf : RegAt a f) :
    ∃ φ : PowerSeries K, coeA (RatFunc.laurent a f) = (φ : LaurentSeries K) ∧
      PowerSeries.constantCoeff φ = RatFunc.eval (RingHom.id K) a f := by
  set P := taylor a (num f) with hP
  set Q := taylor a (denom f) with hQ
  have hQ0 : PowerSeries.constantCoeff (Q : PowerSeries K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ,
      Polynomial.taylor_coeff_zero]
    exact hf
  refine ⟨(P : PowerSeries K) * (Q : PowerSeries K)⁻¹, ?_, ?_⟩
  · have hQL : ((Q : PowerSeries K) : LaurentSeries K) ≠ 0 := by
      intro h
      apply hQ0
      have := (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)) (h.trans (map_zero _).symm)
      simp [this]
    conv_lhs => rw [← RatFunc.num_div_denom f, laurent_div]
    rw [map_div₀, coeA_poly, coeA_poly, div_eq_iff hQL, ← PowerSeries.coe_mul, mul_assoc,
      PowerSeries.inv_mul_cancel _ hQ0, mul_one]
  · rw [map_mul, PowerSeries.constantCoeff_inv, eval_eq', ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe,
      hP, hQ, Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_zero, div_eq_mul_inv]

lemma coeA_C_mul (c : K) (g : RatFunc K) : coeA (RatFunc.C c * g) = c • coeA g := by
  rw [map_mul, ← RatFunc.algebraMap_C, coeA_poly, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

/-- the coefficient of `(X-a)^{-(j+1)}` in the expansion at `a`. -/
noncomputable def ccn (a : K) (n : ℤ) : RatFunc K →ₗ[K] K where
  toFun f := (coeA (RatFunc.laurent a f)).coeff n
  map_add' f g := by simp
  map_smul' c f := by
    have h1 : coeA (RatFunc.laurent a (c • f)) = c • coeA (RatFunc.laurent a f) := by
      rw [map_smul, RatFunc.smul_eq_C_mul, coeA_C_mul]
    show (coeA (RatFunc.laurent a (c • f))).coeff _ = c • (coeA (RatFunc.laurent a f)).coeff _
    rw [h1, HahnSeries.coeff_smul]

noncomputable def cc (a : K) (j : ℕ) : RatFunc K →ₗ[K] K := ccn a (-((j : ℤ) + 1))

lemma cc_apply (a : K) (j : ℕ) (f : RatFunc K) :
    cc a j f = (coeA (RatFunc.laurent a f)).coeff (-((j : ℤ) + 1)) := rfl

lemma cc_of_reg {a : K} {f : RatFunc K} (hf : RegAt a f) (j : ℕ) : cc a j f = 0 := by
  obtain ⟨φ, h1, _⟩ := regular_expansion a f hf
  rw [cc_apply, h1, PowerSeries.coeff_coe]
  have : (-((j : ℤ) + 1)) < 0 := by omega
  rw [if_pos this]

/-- the principal part basis `(X - a)^{-(j+1)}`. -/
noncomputable def pp (a : K) (j : ℕ) : RatFunc K := ((RatFunc.X - RatFunc.C a) ^ (j + 1))⁻¹

lemma XsubC_ne (a : K) : (RatFunc.X - RatFunc.C a : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)

lemma pp_eq_div (a : K) (j : ℕ) :
    pp a j = algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C a) ^ (j + 1)) := by
  simp [pp, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

lemma pp_reg {a b : K} (hab : a ≠ b) (j : ℕ) : RegAt b (pp a j) := by
  intro h
  have hd : denom (pp a j) ∣ (Polynomial.X - Polynomial.C a) ^ (j + 1) := by
    rw [pp_eq_div]; exact denom_div_dvd _ _
  have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd h
  simp [sub_eq_zero] at h2
  exact hab h2.symm

lemma laurent_pp_self (a : K) (j : ℕ) :
    RatFunc.laurent a (pp a j) = (RatFunc.X ^ (j + 1))⁻¹ := by
  simp [pp, laurent_X, laurent_C]

lemma cc_pp_self (a : K) (j j' : ℕ) : cc a j (pp a j') = if j = j' then 1 else 0 := by
  have hX : coeA (RatFunc.X : RatFunc K) = HahnSeries.single 1 1 := RatFunc.coe_X
  rw [cc_apply, laurent_pp_self, map_inv₀, map_pow, hX]
  have h1 : (HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K)⁻¹ = HahnSeries.single (-1) 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    simp [HahnSeries.single_mul_single]
  rw [← inv_pow, h1, HahnSeries.single_pow, HahnSeries.coeff_single]
  simp only [one_pow, nsmul_eq_mul, mul_neg, mul_one]
  by_cases h : j = j'
  · subst h; simp
  · rw [if_neg h]; apply if_neg; omega

lemma cc_pp_other {a b : K} (hab : a ≠ b) (j j' : ℕ) : cc a j (pp b j') = 0 :=
  cc_of_reg (pp_reg hab.symm j') j

lemma regAt_algebraMap (a : K) (c : K) : RegAt a (algebraMap K (RatFunc K) c) := by
  intro h; simp [RatFunc.algebraMap_eq_C, denom_C] at h

lemma regDecomp (a : K) {g : RatFunc K} (hg : RegAt a g) :
    ∃ g₁, RegAt a g₁ ∧ g = RatFunc.C (RatFunc.eval (RingHom.id K) a g) + (RatFunc.X - RatFunc.C a) * g₁ := by
  set N := num g
  set D := denom g
  have hD : D.eval a ≠ 0 := hg
  have hD0 : D ≠ 0 := denom_ne_zero g
  set c := RatFunc.eval (RingHom.id K) a g with hc
  have hc' : c = N.eval a / D.eval a := eval_eq' a g
  have hroot : (N - Polynomial.C c * D).IsRoot a := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hc']; field_simp; ring
  have hmul := (Polynomial.mul_divByMonic_eq_iff_isRoot).2 hroot
  set Q := (N - Polynomial.C c * D) /ₘ (Polynomial.X - Polynomial.C a)
  refine ⟨algebraMap _ _ Q / algebraMap _ _ D, ?_, ?_⟩
  · intro h
    exact hD (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (denom_div_dvd Q D) h)
  · have hDne : (algebraMap K[X] (RatFunc K) D) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hD0
    have hg' : g = algebraMap _ _ N / algebraMap _ _ D := (RatFunc.num_div_denom g).symm
    have hN : algebraMap K[X] (RatFunc K) N = RatFunc.C c * algebraMap _ _ D +
        (RatFunc.X - RatFunc.C a) * algebraMap _ _ Q := by
      have := congrArg (algebraMap K[X] (RatFunc K)) hmul
      simp only [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at this
      linear_combination -this
    rw [hg']
    field_simp
    linear_combination hN

lemma pole_step (a : K) : ∀ (m : ℕ) (g : RatFunc K), RegAt a g →
    ∃ c : ℕ → K, RegAt a (g * ((RatFunc.X - RatFunc.C a) ^ m)⁻¹ - ∑ j ∈ Finset.range m, c j • pp a j) := by
  intro m
  induction m with
  | zero => intro g hg; exact ⟨0, by simpa using hg⟩
  | succ m ih =>
    intro g hg
    obtain ⟨g₁, hg₁, hgeq⟩ := regDecomp a hg
    obtain ⟨c', hc'⟩ := ih g₁ hg₁
    set ga := RatFunc.eval (RingHom.id K) a g with hga
    refine ⟨fun j => if j = m then ga else c' j, ?_⟩
    have hne := XsubC_ne a
    have key : g * ((RatFunc.X - RatFunc.C a) ^ (m + 1))⁻¹ - ∑ j ∈ Finset.range (m + 1),
        (fun j => if j = m then ga else c' j) j • pp a j =
        g₁ * ((RatFunc.X - RatFunc.C a) ^ m)⁻¹ - ∑ j ∈ Finset.range m, c' j • pp a j := by
      rw [Finset.sum_range_succ]
      have : ∑ j ∈ Finset.range m, (fun j => if j = m then ga else c' j) j • pp a j
          = ∑ j ∈ Finset.range m, c' j • pp a j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have : j ≠ m := (Finset.mem_range.1 hj).ne
        simp [this]
      rw [this]
      simp only [if_true]
      rw [hgeq, RatFunc.smul_eq_C_mul, pp]
      field_simp
      ring
    rw [key]; exact hc'

lemma exists_pole (a : K) (f : RatFunc K) :
    ∃ m : ℕ, ∃ c : ℕ → K, RegAt a (f - ∑ j ∈ Finset.range m, c j • pp a j) := by
  by_cases hf : denom f = 0
  · exact absurd hf (denom_ne_zero f)
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (denom f) hf a
  set m := Polynomial.rootMultiplicity a (denom f)
  have hq0 : q.eval a ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.2 h)
  set g : RatFunc K := algebraMap _ _ (num f) / algebraMap _ _ q with hg
  have hgreg : RegAt a g := fun h =>
    hq0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (denom_div_dvd _ _) h)
  have hfg : f = g * ((RatFunc.X - RatFunc.C a) ^ m)⁻¹ := by
    have hqne : (algebraMap K[X] (RatFunc K) q) ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 ?_
      rintro rfl; simp at hq0
    have hd : (algebraMap K[X] (RatFunc K) (denom f)) =
        (RatFunc.X - RatFunc.C a) ^ m * algebraMap _ _ q := by
      conv_lhs => rw [hq]
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have hf' : f = algebraMap _ _ (num f) / algebraMap _ _ (denom f) := (RatFunc.num_div_denom f).symm
    rw [hg]
    have hpow : ((RatFunc.X - RatFunc.C a) ^ m : RatFunc K) ≠ 0 := pow_ne_zero _ (XsubC_ne a)
    conv_lhs => rw [hf', hd]
    field_simp
  obtain ⟨c, hc⟩ := pole_step a m g hgreg
  exact ⟨m, c, by rw [hfg]; exact hc⟩

lemma cc_eq_of_reg (a : K) (f : RatFunc K) (N : ℕ) (c : ℕ → K)
    (h : RegAt a (f - ∑ j ∈ Finset.range N, c j • pp a j)) (j : ℕ) :
    cc a j f = if j < N then c j else 0 := by
  have h0 := cc_of_reg h j
  rw [map_sub, map_sum] at h0
  have : ∑ i ∈ Finset.range N, cc a j (c i • pp a i) = if j < N then c j else 0 := by
    simp only [map_smul, cc_pp_self, smul_eq_mul]
    simp [Finset.sum_ite_eq, Finset.mem_range]
  linear_combination h0 + this

lemma cc_finite (a : K) (f : RatFunc K) : (Function.support fun j => cc a j f).Finite := by
  obtain ⟨N, c, h⟩ := exists_pole a f
  refine (Finset.range N).finite_toSet.subset (fun j hj => ?_)
  by_contra hjN
  apply hj
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hjN
  show cc a j f = 0
  rw [cc_eq_of_reg a f N c h]
  simp [not_lt.2 hjN]

end General

section General2
variable {K : Type*} [Field K]

lemma ccn_laurent (a r : K) (n : ℤ) (f : RatFunc K) :
    ccn a n (RatFunc.laurent r f) = ccn (a + r) n f := by
  show (coeA (RatFunc.laurent a (RatFunc.laurent r f))).coeff n = (coeA (RatFunc.laurent (a + r) f)).coeff n
  rw [RatFunc.laurent_laurent]

lemma cc_laurent (a r : K) (j : ℕ) (f : RatFunc K) :
    cc a j (RatFunc.laurent r f) = cc (a + r) j f := ccn_laurent a r _ f

lemma cc_of_expansion {a : K} {f : RatFunc K} (φ : PowerSeries K)
    (h : coeA (RatFunc.laurent a f) = (φ : LaurentSeries K)) (j : ℕ) : cc a j f = 0 := by
  rw [cc_apply, h, PowerSeries.coeff_coe]
  have : (-((j : ℤ) + 1)) < 0 := by omega
  rw [if_pos this]

noncomputable def ccF (a : K) : RatFunc K →ₗ[K] (ℕ →₀ K) where
  toFun f := Finsupp.ofSupportFinite (fun j => cc a j f) (cc_finite a f)
  map_add' f g := by ext j; simp [Finsupp.ofSupportFinite_coe]
  map_smul' c f := by ext j; simp [Finsupp.ofSupportFinite_coe]

lemma ccF_apply (a : K) (f : RatFunc K) (j : ℕ) : ccF a f j = cc a j f := by
  simp [ccF, Finsupp.ofSupportFinite_coe]

/-- the principal part of `f` at `a`. -/
noncomputable def ppSumL (a : K) : RatFunc K →ₗ[K] RatFunc K :=
  (Finsupp.linearCombination K (pp a)).comp (ccF a)

/-- the pole functional with constants `Z`. -/
noncomputable def poleL {V : Type*} [AddCommGroup V] [Module K V] (a : K) (Z : ℕ → V) :
    RatFunc K →ₗ[K] V :=
  (Finsupp.linearCombination K Z).comp (ccF a)

lemma ppSumL_eq (a : K) (f : RatFunc K) (N : ℕ) (h : ∀ j, N ≤ j → cc a j f = 0) :
    ppSumL a f = ∑ j ∈ Finset.range N, cc a j f • pp a j := by
  simp only [ppSumL, LinearMap.comp_apply, Finsupp.linearCombination_apply]
  have hsub : (ccF a f).support ⊆ Finset.range N := by
    intro j hj
    rw [Finsupp.mem_support_iff, ccF_apply] at hj
    simp only [Finset.mem_range]; by_contra hlt; exact hj (h j (not_lt.1 hlt))
  rw [Finsupp.sum_of_support_subset (ccF a f) hsub (fun i c => c • pp a i) (fun j _ => zero_smul _ _)]
  simp only [ccF_apply]

lemma poleL_eq {V : Type*} [AddCommGroup V] [Module K V] (a : K) (Z : ℕ → V) (f : RatFunc K) (N : ℕ)
    (h : ∀ j, N ≤ j → cc a j f = 0) :
    poleL a Z f = ∑ j ∈ Finset.range N, cc a j f • Z j := by
  simp only [poleL, LinearMap.comp_apply, Finsupp.linearCombination_apply]
  have hsub : (ccF a f).support ⊆ Finset.range N := by
    intro j hj
    rw [Finsupp.mem_support_iff, ccF_apply] at hj
    simp only [Finset.mem_range]; by_contra hlt; exact hj (h j (not_lt.1 hlt))
  rw [Finsupp.sum_of_support_subset (ccF a f) hsub (fun i c => c • Z i) (fun j _ => zero_smul _ _)]
  simp only [ccF_apply]

lemma ppSumL_of_reg {a : K} {f : RatFunc K} (hf : RegAt a f) : ppSumL a f = 0 := by
  rw [ppSumL_eq a f 0 (fun j _ => cc_of_reg hf j)]; simp

lemma poleL_of_reg {V : Type*} [AddCommGroup V] [Module K V] {a : K} {f : RatFunc K} (hf : RegAt a f)
    (Z : ℕ → V) : poleL a Z f = 0 := by
  rw [poleL_eq a Z f 0 (fun j _ => cc_of_reg hf j)]; simp

lemma cc_pp_vanish (a : K) (j' j : ℕ) (h : j' + 1 ≤ j) : cc a j (pp a j') = 0 := by
  rw [cc_pp_self]; rw [if_neg]; omega

lemma ppSumL_pp_self (a : K) (j : ℕ) : ppSumL a (pp a j) = pp a j := by
  rw [ppSumL_eq a _ (j + 1) (fun i hi => cc_pp_vanish a j i hi)]
  simp [cc_pp_self, Finset.sum_ite_eq]

lemma ppSumL_pp_other {a b : K} (hab : a ≠ b) (j : ℕ) : ppSumL a (pp b j) = 0 :=
  ppSumL_of_reg (pp_reg hab.symm j)

lemma poleL_pp_self {V : Type*} [AddCommGroup V] [Module K V] (a : K) (Z : ℕ → V) (j : ℕ) :
    poleL a Z (pp a j) = Z j := by
  rw [poleL_eq a Z _ (j + 1) (fun i hi => cc_pp_vanish a j i hi)]
  simp [cc_pp_self, Finset.sum_ite_eq]

lemma poleL_pp_other {V : Type*} [AddCommGroup V] [Module K V] {a b : K} (hab : a ≠ b) (Z : ℕ → V)
    (j : ℕ) : poleL a Z (pp b j) = 0 :=
  poleL_of_reg (pp_reg hab.symm j) Z

/-- the contiguity operator `T' h = h(y - 1) - v h(y)`. -/
noncomputable def Tp (v : K) : RatFunc K →ₗ[K] RatFunc K where
  toFun h := RatFunc.laurent (-1) h + RatFunc.C (-v) * h
  map_add' f g := by simp [mul_add]; abel
  map_smul' c f := by
    simp only [RingHom.id_apply, map_smul, smul_add, mul_smul_comm]

lemma Tp_apply (v : K) (h : RatFunc K) : Tp v h = RatFunc.laurent (-1) h + RatFunc.C (-v) * h := rfl

lemma Tp_pp (v b : K) (j : ℕ) : Tp v (pp b j) = pp (b + 1) j - v • pp b j := by
  rw [Tp_apply, RatFunc.smul_eq_C_mul, map_neg, neg_mul, ← sub_eq_add_neg]
  congr 1
  have e : RatFunc.laurent (-1) (RatFunc.X - RatFunc.C b) = RatFunc.X - RatFunc.C (b + 1) := by
    simp only [map_sub, RatFunc.laurent_X, RatFunc.laurent_C, map_add, map_neg, map_one]
    ring
  simp only [pp, map_inv₀, map_pow, e]

lemma eval_div_of_ne' (P Q : K[X]) (a : K) (hQ : Q.eval a ≠ 0) :
    RatFunc.eval (RingHom.id K) a (algebraMap _ (RatFunc K) P / algebraMap _ _ Q) =
      P.eval a / Q.eval a := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  set f := (algebraMap _ (RatFunc K) P / algebraMap _ _ Q : RatFunc K) with hf
  have hd : Polynomial.eval₂ (RingHom.id K) a (denom f) ≠ 0 := by
    intro h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id K) a
      (denom_div_dvd P Q) h
    simp at this
    exact hQ this
  have hQ' : Polynomial.eval₂ (RingHom.id K) a (denom (algebraMap _ (RatFunc K) Q)) ≠ 0 := by
    simp [denom_algebraMap]
  have hmul : f * algebraMap _ (RatFunc K) Q = algebraMap _ _ P := by
    rw [hf, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hQ0
  have := congrArg (RatFunc.eval (RingHom.id K) a) hmul
  rw [RatFunc.eval_mul _ _ hd hQ', RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at this
  rw [eq_div_iff hQ]
  simpa using this

lemma ccn_zero_pp (a b : K) (hab : a ≠ b) (j : ℕ) : ccn a 0 (pp b j) = ((a - b) ^ (j + 1))⁻¹ := by
  obtain ⟨φ, h1, h2⟩ := regular_expansion a (pp b j) (pp_reg (Ne.symm hab) j)
  have hq : ((Polynomial.X - Polynomial.C b) ^ (j + 1)).eval a ≠ 0 := by
    simp [sub_eq_zero, hab]
  have he : RatFunc.eval (RingHom.id K) a (pp b j) = ((a - b) ^ (j + 1))⁻¹ := by
    rw [pp_eq_div, eval_div_of_ne' _ _ a hq]
    simp
  show (coeA (RatFunc.laurent a (pp b j))).coeff 0 = _
  rw [h1, PowerSeries.coeff_coe]
  simp only [lt_self_iff_false, if_false, Int.toNat_zero]
  rw [← he, ← h2]
  simpa using PowerSeries.coeff_zero_eq_constantCoeff_apply φ
end General2

section Zp
variable {p : ℕ} [hp : Fact p.Prime]

/-- rational functions whose only poles on `ℤ_p` lie in `A`. -/
noncomputable def DomS (A : Finset ℤ_[p]) : Subalgebra ℚ_[p] (RatFunc ℚ_[p]) where
  carrier := {f | ∀ x : ℤ_[p], x ∉ A → RegAt (x : ℚ_[p]) f}
  mul_mem' := fun {f g} hf hg x hx => (regAtS (x : ℚ_[p])).mul_mem (hf x hx) (hg x hx)
  add_mem' := fun {f g} hf hg x hx => (regAtS (x : ℚ_[p])).add_mem (hf x hx) (hg x hx)
  one_mem' := fun x _ => (regAtS (x : ℚ_[p])).one_mem
  zero_mem' := fun x _ => (regAtS (x : ℚ_[p])).zero_mem
  algebraMap_mem' := fun c x _ => (regAtS (x : ℚ_[p])).algebraMap_mem c

lemma mem_DomS {A : Finset ℤ_[p]} {f : RatFunc ℚ_[p]} :
    f ∈ DomS A ↔ ∀ x : ℤ_[p], x ∉ A → RegAt (x : ℚ_[p]) f := Iff.rfl

lemma mem_RegZ {f : RatFunc ℚ_[p]} : f ∈ RegZ p ↔ ∀ x : ℤ_[p], RegAt (x : ℚ_[p]) f := Iff.rfl

lemma regZ_mem_DomS {A : Finset ℤ_[p]} {f : RatFunc ℚ_[p]} (hf : f ∈ RegZ p) : f ∈ DomS A :=
  fun x _ => hf x

lemma coe_ne_of_ne {a b : ℤ_[p]} (h : a ≠ b) : (a : ℚ_[p]) ≠ (b : ℚ_[p]) :=
  fun h' => h (Subtype.ext h')

lemma pp_mem_DomS {A : Finset ℤ_[p]} {a : ℤ_[p]} (ha : a ∈ A) (j : ℕ) :
    pp (a : ℚ_[p]) j ∈ DomS A :=
  fun x hx => pp_reg (coe_ne_of_ne (fun h => hx (by rw [← h]; exact ha))) j

noncomputable def sumPP (A : Finset ℤ_[p]) (N : ℕ) (f : RatFunc ℚ_[p]) : RatFunc ℚ_[p] :=
  ∑ a ∈ A, ∑ j ∈ Finset.range N, cc (a : ℚ_[p]) j f • pp (a : ℚ_[p]) j

lemma sumPP_stable {A : Finset ℤ_[p]} {N N' : ℕ} {f : RatFunc ℚ_[p]} (hN : N' ≤ N)
    (hv : ∀ a ∈ A, ∀ j, N' ≤ j → cc (a : ℚ_[p]) j f = 0) : sumPP A N f = sumPP A N' f := by
  unfold sumPP
  refine Finset.sum_congr rfl (fun a ha => ?_)
  symm
  refine Finset.sum_subset (Finset.range_mono hN) (fun j _ hj => ?_)
  have : N' ≤ j := by simpa using hj
  rw [hv a ha j this, zero_smul]

lemma sumPP_congr {A : Finset ℤ_[p]} (N : ℕ) {f g : RatFunc ℚ_[p]}
    (h : ∀ a ∈ A, ∀ j, cc (a : ℚ_[p]) j f = cc (a : ℚ_[p]) j g) : sumPP A N f = sumPP A N g := by
  unfold sumPP
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun j _ => ?_))
  rw [h a ha j]

lemma decomp (A : Finset ℤ_[p]) : ∀ f ∈ DomS A, ∃ N : ℕ,
    (∀ a ∈ A, ∀ j, N ≤ j → cc (a : ℚ_[p]) j f = 0) ∧ f - sumPP A N f ∈ RegZ p := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro f hf
    exact ⟨0, by simp, by simpa [sumPP] using (mem_RegZ.2 fun x => hf x (Finset.notMem_empty x))⟩
  | insert b A hb ih =>
    intro f hf
    obtain ⟨M, c, hreg⟩ := exists_pole (b : ℚ_[p]) f
    set g := f - ∑ j ∈ Finset.range M, c j • pp (b : ℚ_[p]) j with hg
    have hgD : g ∈ DomS A := by
      intro x hx
      by_cases hxb : x = b
      · subst hxb; exact hreg
      · have hfx : RegAt (x : ℚ_[p]) f := hf x (by simp [hxb, hx])
        have hs : ∑ j ∈ Finset.range M, c j • pp (b : ℚ_[p]) j ∈ regAtS (x : ℚ_[p]) :=
          Subalgebra.sum_mem _ (fun j _ => Subalgebra.smul_mem _ (pp_reg (coe_ne_of_ne (Ne.symm hxb)) j) _)
        exact Subalgebra.sub_mem _ hfx hs
    obtain ⟨N', hv', hreg'⟩ := ih g hgD
    have hccb : ∀ j, cc (b : ℚ_[p]) j f = if j < M then c j else 0 := cc_eq_of_reg _ f M c hreg
    have hccA : ∀ a ∈ A, ∀ j, cc (a : ℚ_[p]) j f = cc (a : ℚ_[p]) j g := by
      intro a ha j
      have hne : (a : ℚ_[p]) ≠ b := coe_ne_of_ne (fun h => hb (by rw [← h]; exact ha))
      rw [hg, map_sub, map_sum]
      simp [cc_pp_other hne]
    refine ⟨max M N', ?_, ?_⟩
    · intro a ha j hj
      rcases Finset.mem_insert.1 ha with rfl | haA
      · rw [hccb j, if_neg]; exact not_lt.2 (le_trans (le_max_left _ _) hj)
      · rw [hccA a haA j]; exact hv' a haA j (le_trans (le_max_right _ _) hj)
    · have h1 : ∑ j ∈ Finset.range (max M N'), cc (b : ℚ_[p]) j f • pp (b : ℚ_[p]) j =
          ∑ j ∈ Finset.range M, c j • pp (b : ℚ_[p]) j := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_left M N'))]
        · exact Finset.sum_congr rfl (fun j hj => by rw [hccb j, if_pos (Finset.mem_range.1 hj)])
        · intro j _ hj
          have : M ≤ j := by simpa using hj
          rw [hccb j, if_neg (not_lt.2 this), zero_smul]
      have h2 : sumPP A (max M N') f = sumPP A N' g := by
        rw [sumPP_congr _ hccA]
        exact sumPP_stable (le_max_right _ _) hv'
      have : sumPP (insert b A) (max M N') f =
          ∑ j ∈ Finset.range M, c j • pp (b : ℚ_[p]) j + sumPP A N' g := by
        unfold sumPP at h2 ⊢
        rw [Finset.sum_insert hb, h1, h2]
      rw [this, ← sub_sub]
      exact hreg'

end Zp

section Zp2
variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def remG (A : Finset ℤ_[p]) : RatFunc ℚ_[p] →ₗ[ℚ_[p]] RatFunc ℚ_[p] :=
  LinearMap.id - ∑ a ∈ A, ppSumL (a : ℚ_[p])

lemma remG_apply (A : Finset ℤ_[p]) (f : RatFunc ℚ_[p]) :
    remG A f = f - ∑ a ∈ A, ppSumL (a : ℚ_[p]) f := by
  simp [remG, LinearMap.sum_apply]

lemma remG_mem {A : Finset ℤ_[p]} {f : RatFunc ℚ_[p]} (hf : f ∈ DomS A) : remG A f ∈ RegZ p := by
  obtain ⟨N, hv, hr⟩ := decomp A f hf
  have : ∑ a ∈ A, ppSumL (a : ℚ_[p]) f = sumPP A N f :=
    Finset.sum_congr rfl (fun a ha => ppSumL_eq _ _ N (hv a ha))
  rw [remG_apply, this]; exact hr

lemma remG_of_reg {A : Finset ℤ_[p]} {f : RatFunc ℚ_[p]} (hf : f ∈ RegZ p) : remG A f = f := by
  rw [remG_apply, Finset.sum_eq_zero (fun a _ => ppSumL_of_reg (hf a)), sub_zero]

lemma remG_pp {A : Finset ℤ_[p]} {a : ℤ_[p]} (ha : a ∈ A) (j : ℕ) :
    remG A (pp (a : ℚ_[p]) j) = 0 := by
  rw [remG_apply, Finset.sum_eq_single a (fun b _ hba => ppSumL_pp_other (coe_ne_of_ne hba) j)
    (fun h => absurd ha h), ppSumL_pp_self, sub_self]

noncomputable def poleT {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (A : Finset ℤ_[p])
    (Z : ℤ_[p] → ℕ → V) : RatFunc ℚ_[p] →ₗ[ℚ_[p]] V :=
  ∑ a ∈ A, poleL (a : ℚ_[p]) (Z a)

lemma poleT_of_reg {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (A : Finset ℤ_[p])
    (Z : ℤ_[p] → ℕ → V) {f : RatFunc ℚ_[p]} (hf : f ∈ RegZ p) : poleT A Z f = 0 := by
  simp only [poleT, LinearMap.sum_apply]
  exact Finset.sum_eq_zero (fun a _ => poleL_of_reg (hf a) _)

lemma poleT_pp {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] {A : Finset ℤ_[p]}
    (Z : ℤ_[p] → ℕ → V) {a : ℤ_[p]} (ha : a ∈ A) (j : ℕ) :
    poleT A Z (pp (a : ℚ_[p]) j) = Z a j := by
  simp only [poleT, LinearMap.sum_apply]
  rw [Finset.sum_eq_single a (fun b _ hba => poleL_pp_other (coe_ne_of_ne hba) _ j)
    (fun h => absurd ha h), poleL_pp_self]

noncomputable def lam0 (v : ℤ_[p]) (hv : IsUnit (1 - v)) (A : Finset ℤ_[p]) {V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] (Z : ℤ_[p] → ℕ → V) (vone : V) :
    (DomS A).toSubmodule →ₗ[ℚ_[p]] V where
  toFun f := (muReg v hv ⟨remG A f.1, remG_mem f.2⟩) • vone + poleT A Z f.1
  map_add' f g := by
    have h : (⟨remG A (f + g).1, remG_mem (f + g).2⟩ : RegZ p) =
        ⟨remG A f.1, remG_mem f.2⟩ + ⟨remG A g.1, remG_mem g.2⟩ :=
      Subtype.ext (by simp [map_add])
    rw [h, map_add, add_smul]
    simp only [Submodule.coe_add, map_add]
    abel
  map_smul' c f := by
    have h : (⟨remG A (c • f).1, remG_mem (c • f).2⟩ : RegZ p) =
        c • ⟨remG A f.1, remG_mem f.2⟩ := Subtype.ext (by simp [map_smul])
    rw [h, map_smul]
    simp [smul_add, smul_smul]

lemma lam0_reg (v : ℤ_[p]) (hv : IsUnit (1 - v)) (A : Finset ℤ_[p]) {V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] (Z : ℤ_[p] → ℕ → V) (vone : V) {f : RatFunc ℚ_[p]}
    (hf : f ∈ RegZ p) :
    lam0 v hv A Z vone ⟨f, regZ_mem_DomS hf⟩ = muReg v hv ⟨f, hf⟩ • vone := by
  show (muReg v hv ⟨remG A f, _⟩) • vone + poleT A Z f = _
  have : (⟨remG A f, remG_mem (regZ_mem_DomS hf)⟩ : RegZ p) = ⟨f, hf⟩ := Subtype.ext (remG_of_reg hf)
  rw [this, poleT_of_reg A Z hf, add_zero]

lemma lam0_pp (v : ℤ_[p]) (hv : IsUnit (1 - v)) (A : Finset ℤ_[p]) {V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] (Z : ℤ_[p] → ℕ → V) (vone : V) {a : ℤ_[p]} (ha : a ∈ A)
    (j : ℕ) : lam0 v hv A Z vone ⟨pp (a : ℚ_[p]) j, pp_mem_DomS ha j⟩ = Z a j := by
  show (muReg v hv ⟨remG A (pp (a : ℚ_[p]) j), _⟩) • vone + poleT A Z (pp (a : ℚ_[p]) j) = _
  have : (⟨remG A (pp (a : ℚ_[p]) j), remG_mem (pp_mem_DomS ha j)⟩ : RegZ p) = 0 :=
    Subtype.ext (remG_pp ha j)
  rw [this, map_zero, zero_smul, zero_add, poleT_pp Z ha]

lemma exists_ext (v : ℤ_[p]) (hv : IsUnit (1 - v)) (A : Finset ℤ_[p]) {V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] (Z : ℤ_[p] → ℕ → V) (vone : V) :
    ∃ T : RatFunc ℚ_[p] →ₗ[ℚ_[p]] V, ∀ f (hf : f ∈ DomS A), T f = lam0 v hv A Z vone ⟨f, hf⟩ := by
  obtain ⟨T, hT⟩ := LinearMap.exists_extend (lam0 v hv A Z vone)
  exact ⟨T, fun f hf => by
    exact LinearMap.congr_fun hT ⟨f, hf⟩⟩

/-- the contiguity relation for the extension, from the chain relation of the constants. -/
theorem contig_core (v : ℤ_[p]) (hv : IsUnit (1 - v)) (A : Finset ℤ_[p]) {V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] (Z : ℤ_[p] → ℕ → V) (vone : V)
    (T : RatFunc ℚ_[p] →ₗ[ℚ_[p]] V)
    (hT : ∀ f (hf : f ∈ DomS A), T f = lam0 v hv A Z vone ⟨f, hf⟩)
    (hchain : ∀ a ∈ A, a + 1 ∈ A → (a : ℚ_[p]) ≠ -1 → ∀ j,
      Z (a + 1) j = (v : ℚ_[p]) • Z a j + ((-1 - (a : ℚ_[p])) ^ (j + 1))⁻¹ • vone)
    (h : RatFunc ℚ_[p]) (hh : h ∈ DomS A) (hTh : Tp (v : ℚ_[p]) h ∈ DomS A)
    (hreg : ∃ φ : PowerSeries ℚ_[p], coeA (RatFunc.laurent (-1) h) = (φ : LaurentSeries ℚ_[p])) :
    T (Tp (v : ℚ_[p]) h) = ccn (-1) 0 h • vone := by
  classical
  obtain ⟨φ, hφ⟩ := hreg
  obtain ⟨N, hvan, hmem⟩ := decomp A h hh
  set hr := h - sumPP A N h with hhr
  set A' := A.filter (fun a : ℤ_[p] => a + 1 ∈ A ∧ (a : ℚ_[p]) ≠ -1) with hA'
  have hzero : ∀ a ∈ A, a ∉ A' → ∀ j, cc (a : ℚ_[p]) j h = 0 := by
    intro a ha haA' j
    by_cases h1 : a + 1 ∈ A
    · have h2 : (a : ℚ_[p]) = -1 := by
        by_contra h2; exact haA' (Finset.mem_filter.2 ⟨ha, h1, h2⟩)
      rw [h2]; exact cc_of_expansion φ hφ j
    · have hx := hTh (a + 1) h1
      have hhx := hh (a + 1) h1
      have h0 := cc_of_reg hx j
      have e : ((a + 1 : ℤ_[p]) : ℚ_[p]) + -1 = (a : ℚ_[p]) := by push_cast; ring
      rw [Tp_apply, map_add, cc_laurent, e, ← RatFunc.smul_eq_C_mul, map_smul,
        cc_of_reg hhx, smul_zero, add_zero] at h0
      exact h0
  have hsum : sumPP A N h = sumPP A' N h := by
    unfold sumPP
    refine (Finset.sum_subset (Finset.filter_subset _ _) (fun a ha hna => ?_)).symm
    exact Finset.sum_eq_zero (fun j _ => by rw [hzero a ha hna j, zero_smul])
  have hdec : h = hr + sumPP A' N h := by rw [hhr, ← hsum]; abel
  -- the regular part
  have hrT : Tp (v : ℚ_[p]) hr ∈ RegZ p := by
    rw [Tp_apply]
    refine (RegZ p).add_mem (DenOK.laurent_neg hmem) ((RegZ p).mul_mem ?_ hmem)
    rw [← RatFunc.algebraMap_eq_C]; exact (RegZ p).algebraMap_mem _
  have hS : T (Tp (v : ℚ_[p]) hr) = ccn (-1) 0 hr • vone := by
    rw [hT _ (regZ_mem_DomS hrT), lam0_reg v hv A Z vone hrT]
    congr 1
    have hc := muReg_contig v hv ⟨hr, hmem⟩ ⟨Tp (v : ℚ_[p]) hr, hrT⟩ rfl
    rw [hc]
    obtain ⟨ψ, hψ, hψ0⟩ := regular_expansion (-1 : ℚ_[p]) hr (by
      have := hmem (-1)
      show (denom hr).eval (-1) ≠ 0
      simpa using this)
    show _ = (coeA (RatFunc.laurent (-1) hr)).coeff 0
    rw [hψ, PowerSeries.coeff_coe]
    simpa [hψ0] using (PowerSeries.coeff_zero_eq_constantCoeff_apply ψ).trans hψ0
  set S := sumPP A' N h with hSdef
  have hTS : T (Tp (v : ℚ_[p]) S) = ∑ a ∈ A', ∑ j ∈ Finset.range N,
      (cc (a : ℚ_[p]) j h * ((-1 - (a : ℚ_[p])) ^ (j + 1))⁻¹) • vone := by
    have : Tp (v : ℚ_[p]) S = ∑ a ∈ A', ∑ j ∈ Finset.range N,
        cc (a : ℚ_[p]) j h • (pp ((a : ℚ_[p]) + 1) j - (v : ℚ_[p]) • pp (a : ℚ_[p]) j) := by
      simp only [hSdef, sumPP, map_sum, map_smul, Tp_pp]
    rw [this, map_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    obtain ⟨haA, ha1, ha2⟩ := Finset.mem_filter.1 ha
    rw [map_smul, map_sub, map_smul]
    have e1 : pp ((a : ℚ_[p]) + 1) j = pp ((a + 1 : ℤ_[p]) : ℚ_[p]) j := by push_cast; rfl
    rw [e1, hT _ (pp_mem_DomS ha1 j), lam0_pp v hv A Z vone ha1, hT _ (pp_mem_DomS haA j),
      lam0_pp v hv A Z vone haA, hchain a haA ha1 ha2 j, add_sub_cancel_left, smul_smul]
  have hcc : ccn (-1) 0 h = ccn (-1) 0 hr + ∑ a ∈ A', ∑ j ∈ Finset.range N,
      cc (a : ℚ_[p]) j h * ((-1 - (a : ℚ_[p])) ^ (j + 1))⁻¹ := by
    conv_lhs => rw [hdec]
    rw [map_add]
    congr 1
    simp only [hSdef, sumPP, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun j _ => ?_))
    obtain ⟨haA, ha1, ha2⟩ := Finset.mem_filter.1 ha
    rw [ccn_zero_pp (-1) (a : ℚ_[p]) (Ne.symm ha2) j]
  have e : Tp (v : ℚ_[p]) h = Tp (v : ℚ_[p]) hr + Tp (v : ℚ_[p]) S := by
    rw [← map_add, ← hdec]
  rw [e, map_add, hS, hTS, hcc]
  simp only [add_smul, Finset.sum_smul]

end Zp2
end CatalanCore.Uniform.Content.Generic.TheoremD.Existence
