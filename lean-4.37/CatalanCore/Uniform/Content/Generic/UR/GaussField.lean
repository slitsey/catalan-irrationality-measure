module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Basic
public import CatalanCore.Content.GaussMv

@[expose] public section

/-!
# The Gauss field `K = ℚ_p(X_σ)` and its valuation (spec §1.1)

* `gv f`: the minimum of the `p`-adic valuations of the coefficients of `f ∈ ℚ_p[X_σ]`;
  `gv_mul` is Gauss's lemma (reduction mod `p`: `𝔽_p[X_σ]` is a domain), so `gaussValA` is an `AddValuation`.
* `gaussVal`: its extension to the fraction field `FractionRing (MvPolynomial σ ℚ_[p])`.
* `GaussCompat`: the valuation extends the `p`-adic valuation of `ℚ_p`; `gaussVal_compat` proves it.
-/

namespace CatalanCore.Uniform.Content.Generic.UR.GaussField

open MvPolynomial

section Basic
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- The Gauss valuation of a polynomial over `ℚ_p`: the least valuation of a coefficient. -/
noncomputable def gv (f : MvPolynomial σ ℚ_[p]) : WithTop ℤ :=
  f.support.inf fun m => Padic.addValuation (f.coeff m)

lemma gv_le_coeff (f : MvPolynomial σ ℚ_[p]) (m : σ →₀ ℕ) :
    gv f ≤ Padic.addValuation (f.coeff m) := by
  by_cases hm : m ∈ f.support
  · exact Finset.inf_le hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]; simp

lemma le_gv_iff {c : WithTop ℤ} {f : MvPolynomial σ ℚ_[p]} :
    c ≤ gv f ↔ ∀ m, c ≤ Padic.addValuation (f.coeff m) :=
  ⟨fun h m => h.trans (gv_le_coeff f m), fun h => Finset.le_inf fun m _ => h m⟩

lemma gv_zero : gv (0 : MvPolynomial σ ℚ_[p]) = ⊤ := by simp [gv]

lemma gv_C (x : ℚ_[p]) : gv (C x : MvPolynomial σ ℚ_[p]) = Padic.addValuation x := by
  classical
  refine le_antisymm ?_ ?_
  · have := gv_le_coeff (C x : MvPolynomial σ ℚ_[p]) 0
    simpa [coeff_C] using this
  · rw [le_gv_iff]
    intro m
    rw [coeff_C]
    split_ifs with h
    · exact le_rfl
    · simp

lemma gv_one : gv (1 : MvPolynomial σ ℚ_[p]) = 0 := by
  have := gv_C (σ := σ) (1 : ℚ_[p])
  rw [map_one] at this
  simpa using this

lemma gv_add (f g : MvPolynomial σ ℚ_[p]) : min (gv f) (gv g) ≤ gv (f + g) := by
  rw [le_gv_iff]
  intro m
  rw [MvPolynomial.coeff_add]
  exact (min_le_min (gv_le_coeff f m) (gv_le_coeff g m)).trans (AddValuation.map_add _ _ _)

lemma gv_mul_ge (f g : MvPolynomial σ ℚ_[p]) : gv f + gv g ≤ gv (f * g) := by
  classical
  rw [le_gv_iff]
  intro m
  rw [coeff_mul]
  refine AddValuation.map_le_sum _ fun x _ => ?_
  rw [AddValuation.map_mul]
  exact add_le_add (gv_le_coeff f _) (gv_le_coeff g _)

lemma exists_coeff_eq_gv (f : MvPolynomial σ ℚ_[p]) (hf : f ≠ 0) :
    ∃ m ∈ f.support, gv f = Padic.addValuation (f.coeff m) := by
  have hne : f.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    exact fun h => hf (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_inf f.support hne (fun m => Padic.addValuation (f.coeff m))
  exact ⟨m, hm, hm'⟩

lemma gv_ne_top (f : MvPolynomial σ ℚ_[p]) (hf : f ≠ 0) : gv f ≠ ⊤ := by
  obtain ⟨m, hmem, hm⟩ := exists_coeff_eq_gv f hf
  rw [hm]
  intro h
  exact (MvPolynomial.mem_support_iff.1 hmem) ((AddValuation.top_iff _).1 h)

lemma addVal_nonneg_iff (c : ℚ_[p]) : 0 ≤ Padic.addValuation c ↔ ‖c‖ ≤ 1 := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Padic.addValuation.apply hc, Padic.norm_le_one_iff_val_nonneg]
    exact WithTop.coe_nonneg

lemma addVal_eq_zero_iff (c : ℚ_[p]) (hc : c ≠ 0) : Padic.addValuation c = 0 ↔ ‖c‖ = 1 := by
  rw [Padic.addValuation.apply hc, Padic.norm_eq_zpow_neg_valuation hc]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  constructor
  · intro h
    have : c.valuation = 0 := by exact_mod_cast h
    simp [this]
  · intro h
    have := (zpow_eq_one_iff_right₀ (by positivity) hp1.ne').1 h
    have h2 : c.valuation = 0 := by omega
    simp [h2]

lemma toZMod_ne_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  have h1 : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rw [Ne, h1, not_lt]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) h, fun h => h.ge⟩

lemma exists_lift (f : MvPolynomial σ ℚ_[p]) (h : 0 ≤ gv f) :
    ∃ f' : MvPolynomial σ ℤ_[p], f'.map (algebraMap ℤ_[p] ℚ_[p]) = f := by
  have : f ∈ Set.range (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p])) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    have hn := (addVal_nonneg_iff _).1 (h.trans (gv_le_coeff f m))
    exact ⟨⟨_, hn⟩, rfl⟩
  exact this

lemma norm_algebraMap_zp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] ℚ_[p] x‖ = ‖x‖ := rfl

lemma gv_mul_le_zero {f g : MvPolynomial σ ℚ_[p]} (hf : gv f = 0) (hg : gv g = 0) :
    gv (f * g) ≤ 0 := by
  have hf0 : f ≠ 0 := fun h => by simp [h, gv_zero] at hf
  have hg0 : g ≠ 0 := fun h => by simp [h, gv_zero] at hg
  obtain ⟨f', rfl⟩ := exists_lift f hf.ge
  obtain ⟨g', rfl⟩ := exists_lift g hg.ge
  obtain ⟨m1, _, hm1⟩ := exists_coeff_eq_gv _ hf0
  obtain ⟨m2, _, hm2⟩ := exists_coeff_eq_gv _ hg0
  rw [hf, MvPolynomial.coeff_map] at hm1
  rw [hg, MvPolynomial.coeff_map] at hm2
  have key : ∀ (h' : MvPolynomial σ ℤ_[p]) (m : σ →₀ ℕ),
      (0 : WithTop ℤ) = Padic.addValuation (algebraMap ℤ_[p] ℚ_[p] (h'.coeff m)) →
      PadicInt.toZMod (h'.coeff m) ≠ 0 := by
    intro h' m hm
    rw [toZMod_ne_zero_iff]
    have hne : algebraMap ℤ_[p] ℚ_[p] (h'.coeff m) ≠ 0 := by
      intro h0; rw [h0] at hm; simp at hm
    have := (addVal_eq_zero_iff _ hne).1 hm.symm
    rwa [norm_algebraMap_zp] at this
  have hc1 := key f' m1 hm1
  have hc2 := key g' m2 hm2
  have hne : MvPolynomial.map (PadicInt.toZMod (p := p)) f' *
      MvPolynomial.map (PadicInt.toZMod (p := p)) g' ≠ 0 := by
    refine mul_ne_zero (fun h => hc1 ?_) (fun h => hc2 ?_)
    · have := congrArg (fun q => q.coeff m1) h
      rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    · have := congrArg (fun q => q.coeff m2) h
      rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hne
  rw [← map_mul, MvPolynomial.coeff_map] at hm
  have hn1 := (toZMod_ne_zero_iff _).1 hm
  have hne0 : algebraMap ℤ_[p] ℚ_[p] ((f' * g').coeff m) ≠ 0 := by
    intro h0
    have : ‖algebraMap ℤ_[p] ℚ_[p] ((f' * g').coeff m)‖ = 0 := by rw [h0]; simp
    rw [norm_algebraMap_zp, hn1] at this
    exact one_ne_zero this
  rw [← map_mul]
  calc gv (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) (f' * g'))
      ≤ Padic.addValuation ((MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) (f' * g')).coeff m) :=
        gv_le_coeff _ m
    _ = 0 := by
        rw [MvPolynomial.coeff_map]
        exact (addVal_eq_zero_iff _ hne0).2 (by rw [norm_algebraMap_zp]; exact hn1)

lemma addVal_p_zpow (n : ℤ) : Padic.addValuation ((p : ℚ_[p]) ^ n) = (n : WithTop ℤ) := by
  have hne : ((p : ℚ_[p]) ^ n) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [Padic.addValuation.apply hne, Padic.valuation_zpow, Padic.valuation_p]
  simp

lemma gv_scale (f : MvPolynomial σ ℚ_[p]) (hf : f ≠ 0) (a : ℤ) (ha : gv f = a) :
    gv (C ((p : ℚ_[p]) ^ (-a)) * f) = 0 := by
  have h0 : ((-a : ℤ) : WithTop ℤ) + (a : WithTop ℤ) = 0 := by
    rw [← WithTop.coe_add]; simp
  refine le_antisymm ?_ ?_
  · obtain ⟨m, _, hm⟩ := exists_coeff_eq_gv f hf
    have := gv_le_coeff (C ((p : ℚ_[p]) ^ (-a)) * f) m
    rw [MvPolynomial.coeff_C_mul, AddValuation.map_mul, addVal_p_zpow, ← hm, ha, h0] at this
    exact this
  · have := gv_mul_ge (C ((p : ℚ_[p]) ^ (-a))) f
    rw [gv_C, addVal_p_zpow, ha, h0] at this
    exact this

theorem gv_mul (f g : MvPolynomial σ ℚ_[p]) : gv (f * g) = gv f + gv g := by
  refine le_antisymm ?_ (gv_mul_ge f g)
  by_cases hf : f = 0
  · simp [hf, gv_zero]
  by_cases hg : g = 0
  · simp [hg, gv_zero]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (gv_ne_top f hf)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (gv_ne_top g hg)
  have h1 := gv_scale f hf a ha.symm
  have h2 := gv_scale g hg b hb.symm
  have h3 := gv_mul_le_zero h1 h2
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : C ((p : ℚ_[p]) ^ (-a)) * f * (C ((p : ℚ_[p]) ^ (-b)) * g) =
      C ((p : ℚ_[p]) ^ (-(a + b))) * (f * g) := by
    rw [show (p : ℚ_[p]) ^ (-(a + b)) = (p : ℚ_[p]) ^ (-a) * (p : ℚ_[p]) ^ (-b) by
      rw [neg_add, zpow_add₀ hp0], map_mul]
    ring
  rw [e] at h3
  have h4 := gv_mul_ge (C ((p : ℚ_[p]) ^ (-(a + b)))) (f * g)
  rw [gv_C, addVal_p_zpow] at h4
  have h5 := h4.trans h3
  rw [← ha, ← hb, ← WithTop.coe_add]
  generalize gv (f * g) = X at h5 ⊢
  induction X using WithTop.recTopCoe with
  | top => simp at h5
  | coe c =>
    have h6 : -(a + b) + c ≤ 0 := by rw [← WithTop.coe_add] at h5; exact_mod_cast h5
    exact_mod_cast (by omega : c ≤ a + b)

end Basic

section Field
variable (p : ℕ) [hp : Fact p.Prime] (σ : Type*)

/-- **The Gauss valuation** on `ℚ_p[X_σ]` (Gauss's lemma, `gv_mul`). -/
noncomputable def gaussValA : AddValuation (MvPolynomial σ ℚ_[p]) (WithTop ℤ) :=
  AddValuation.of gv gv_zero gv_one gv_add gv_mul

/-- The Gauss field `K = ℚ_p(X_σ)`. -/
abbrev GaussK := FractionRing (MvPolynomial σ ℚ_[p])

instance gaussSuppPrime : (Valuation.supp (gaussValA p σ)).IsPrime := by
  have h : Valuation.supp (gaussValA p σ) = ⊥ := by
    ext x
    rw [Ideal.mem_bot]
    constructor
    · intro hx
      have h1 : gaussValA p σ x = ⊤ := (AddValuation.mem_supp_iff _ _).1 hx
      by_contra hne
      exact gv_ne_top x hne h1
    · rintro rfl; exact Submodule.zero_mem _
  rw [h]; infer_instance

lemma gaussValA_supp : nonZeroDivisors (MvPolynomial σ ℚ_[p]) ≤ (Valuation.supp (gaussValA p σ)).primeCompl := by
  intro s hs h
  have h1 : gaussValA p σ s = ⊤ := (AddValuation.mem_supp_iff _ _).1 h
  have h2 : s = 0 := by
    by_contra hne
    exact gv_ne_top s hne h1
  exact nonZeroDivisors.ne_zero hs h2

/-- **The Gauss valuation of `K = ℚ_p(X_σ)`**, extended from the polynomial ring. -/
noncomputable def gaussVal : AddValuation (GaussK p σ) (WithTop ℤ) :=
  Valuation.extendToLocalization (gaussValA p σ) (gaussValA_supp p σ) (GaussK p σ)

end Field

section Compat
variable (p : ℕ) [hp : Fact p.Prime] (σ : Type*)

/-- The valuation `w` of a field `K` over `ℚ_p` extends the `p`-adic valuation of `ℚ_p`:
`‖x‖ ≤ p^{-n}` gives `n ≤ w x`. -/
def GaussCompat {K : Type*} [Field K] [Algebra ℚ_[p] K] (w : AddValuation K (WithTop ℤ)) : Prop :=
  ∀ (x : ℚ_[p]) (n : ℤ), ‖x‖ ≤ (p : ℝ) ^ (-n) → ((n : ℤ) : WithTop ℤ) ≤ w (algebraMap ℚ_[p] K x)

lemma gaussVal_algebraMap (x : ℚ_[p]) :
    gaussVal p σ (algebraMap ℚ_[p] (GaussK p σ) x) = Padic.addValuation x := by
  have h1 : algebraMap ℚ_[p] (GaussK p σ) x =
      algebraMap (MvPolynomial σ ℚ_[p]) (GaussK p σ) (C x) := by
    rw [← MvPolynomial.algebraMap_eq]
    exact IsScalarTower.algebraMap_apply ℚ_[p] (MvPolynomial σ ℚ_[p]) (GaussK p σ) x
  rw [h1]
  exact (Valuation.extendToLocalization_apply_map_apply (gaussValA p σ) (gaussValA_supp p σ)
    (GaussK p σ) (C x)).trans (gv_C x)

/-- **`K = ℚ_p(X_σ)` with the Gauss valuation is a Gauss-compatible field.** -/
theorem gaussVal_compat : GaussCompat p (gaussVal p σ) := by
  intro x n hx
  rw [gaussVal_algebraMap]
  by_cases h0 : x = 0
  · simp [h0]
  · rw [Padic.addValuation.apply h0]
    rw [Padic.norm_eq_zpow_neg_valuation h0] at hx
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have h2 := (zpow_le_zpow_iff_right₀ hp1).1 hx
    exact_mod_cast (by omega : n ≤ x.valuation)

end Compat

section Compare
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

lemma locRing_iff_norm (q : ℚ) : q ∈ CatalanCore.Basic.LocRing p ↔ ‖(q : ℚ_[p])‖ ≤ 1 := by
  constructor
  · intro h
    exact Padic.norm_rat_le_one (CatalanCore.Basic.mem_locRing.1 h)
  · intro h
    rw [CatalanCore.Basic.mem_locRing]
    intro hd
    have hnum : ¬ (p : ℤ) ∣ q.num := by
      intro h2
      have h3 : p ∣ q.num.natAbs := Int.natCast_dvd.1 h2
      exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced h3 hd |>.symm ▸ rfl)
    have hc : IsCoprime q.num (p : ℤ) :=
      ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp.out).irreducible).2 hnum).symm
    have h1 : ‖(q.num : ℚ_[p])‖ = 1 := Padic.norm_intCast_eq_one_iff.2 hc
    have h2 : ‖(q.den : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 hd
    have hq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [hq, norm_div, h1] at h
    have hd0 : 0 < ‖(q.den : ℚ_[p])‖ := by
      rw [norm_pos_iff]; exact_mod_cast q.den_nz
    rw [div_le_one hd0] at h
    linarith

/-- **Comparison with `Content/GaussMv`**: on `ℚ`-coefficient polynomials the Gauss valuation `gv` is
bounded below by `e` exactly when `GV p e` holds. -/
theorem gv_comparison (e : ℤ) (f : MvPolynomial σ ℚ) :
    CatalanCore.Content.GV p e f ↔
      ((e : ℤ) : WithTop ℤ) ≤ gv (MvPolynomial.map (algebraMap ℚ ℚ_[p]) f) := by
  rw [le_gv_iff]
  unfold CatalanCore.Content.GV
  refine forall_congr' fun m => ?_
  rw [MvPolynomial.coeff_map, locRing_iff_norm]
  have h1 : (((p : ℚ) ^ (-e) * f.coeff m : ℚ) : ℚ_[p]) = (p : ℚ_[p]) ^ (-e) * ((f.coeff m : ℚ) : ℚ_[p]) := by
    push_cast; rfl
  rw [h1, ← addVal_nonneg_iff, AddValuation.map_mul, addVal_p_zpow]
  show _ ↔ _ ≤ Padic.addValuation ((f.coeff m : ℚ) : ℚ_[p])
  generalize Padic.addValuation ((f.coeff m : ℚ) : ℚ_[p]) = X
  induction X using WithTop.recTopCoe with
  | top => simp
  | coe c =>
    rw [← WithTop.coe_add, WithTop.coe_nonneg, WithTop.coe_le_coe]
    omega

end Compare

section Topology
variable (p : ℕ) [hp : Fact p.Prime] (σ : Type*)

lemma gaussVal_ne_top {x : GaussK p σ} (hx : x ≠ 0) : gaussVal p σ x ≠ ⊤ :=
  fun h => hx ((AddValuation.top_iff _).1 h)

open scoped Classical in
/-- The ultrametric absolute value `p^{-w(x)}` of the Gauss field (`0` at `0`). -/
noncomputable def gaussNormFn (x : GaussK p σ) : ℝ :=
  if x = 0 then 0 else (p : ℝ) ^ (-((gaussVal p σ x).untopD 0))

open scoped Classical in
lemma gaussNormFn_def (x : GaussK p σ) :
    gaussNormFn p σ x = if x = 0 then 0 else (p : ℝ) ^ (-((gaussVal p σ x).untopD 0)) := rfl

lemma gaussNormFn_of_val {x : GaussK p σ} {m : ℤ} (hx : gaussVal p σ x = m) :
    gaussNormFn p σ x = (p : ℝ) ^ (-m) := by
  have hne : x ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hx
    exact WithTop.top_ne_coe hx
  rw [gaussNormFn_def]
  rw [if_neg hne, hx]
  simp

lemma gaussNormFn_nonneg (x : GaussK p σ) : 0 ≤ gaussNormFn p σ x := by
  rw [gaussNormFn_def]
  split_ifs
  · exact le_rfl
  · exact (zpow_pos (by exact_mod_cast hp.out.pos) _).le

lemma gaussNormFn_ultra (x y : GaussK p σ) :
    gaussNormFn p σ (x + y) ≤ max (gaussNormFn p σ x) (gaussNormFn p σ y) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpos : ∀ m : ℤ, 0 < (p : ℝ) ^ m := fun m => zpow_pos (by linarith) m
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hxy : x + y = 0
  · have : gaussNormFn p σ (x + y) = 0 := by rw [gaussNormFn_def]; simp [hxy]
    rw [this]
    exact le_max_of_le_left (gaussNormFn_nonneg p σ x)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (gaussVal_ne_top p σ hx)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (gaussVal_ne_top p σ hy)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (gaussVal_ne_top p σ hxy)
  have hmin : min (a : WithTop ℤ) b ≤ c := by
    rw [ha, hb, hc]; exact AddValuation.map_add _ _ _
  rw [gaussNormFn_of_val p σ ha.symm, gaussNormFn_of_val p σ hb.symm, gaussNormFn_of_val p σ hc.symm]
  have hmin' : min a b ≤ c := by exact_mod_cast hmin
  rcases le_total a b with hab | hab
  · refine le_max_of_le_left ?_
    exact zpow_le_zpow_right₀ hp1.le (by omega)
  · refine le_max_of_le_right ?_
    exact zpow_le_zpow_right₀ hp1.le (by omega)

lemma gaussNormFn_eq_zero (x : GaussK p σ) : gaussNormFn p σ x = 0 ↔ x = 0 := by
  rw [gaussNormFn_def]
  constructor
  · intro h
    by_contra hne
    rw [if_neg hne] at h
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).ne' h
  · intro h; simp [h]

lemma gaussNormFn_mul (x y : GaussK p σ) :
    gaussNormFn p σ (x * y) = gaussNormFn p σ x * gaussNormFn p σ y := by
  by_cases hx : x = 0
  · simp [gaussNormFn_def, hx]
  by_cases hy : y = 0
  · simp [gaussNormFn_def, hy]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (gaussVal_ne_top p σ hx)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (gaussVal_ne_top p σ hy)
  have hxy : gaussVal p σ (x * y) = ((a + b : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, ← ha, ← hb]; norm_cast
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [gaussNormFn_of_val p σ hxy, gaussNormFn_of_val p σ ha.symm, gaussNormFn_of_val p σ hb.symm,
    neg_add, zpow_add₀ hp0]

/-- The absolute value `p^{-w}` of `K = ℚ_p(X_σ)`. -/
noncomputable def gaussAbs : AbsoluteValue (GaussK p σ) ℝ :=
  { toFun := gaussNormFn p σ
    map_mul' := gaussNormFn_mul p σ
    nonneg' := gaussNormFn_nonneg p σ
    eq_zero' := gaussNormFn_eq_zero p σ
    add_le' := fun x y =>
      (gaussNormFn_ultra p σ x y).trans
        (max_le_add_of_nonneg (gaussNormFn_nonneg p σ x) (gaussNormFn_nonneg p σ y)) }

/-- The normed-field structure of `K = ℚ_p(X_σ)` from the Gauss absolute value. -/
@[instance_reducible] noncomputable def gaussNF : NormedField (GaussK p σ) := (gaussAbs p σ).toNormedField

/-- The valuation topology of `K = ℚ_p(X_σ)`. -/
@[instance_reducible] noncomputable def gaussTop : TopologicalSpace (GaussK p σ) :=
  (gaussNF p σ).toUniformSpace.toTopologicalSpace

attribute [local instance] gaussNF

lemma gaussAbs_apply (x : GaussK p σ) : gaussAbs p σ x = gaussNormFn p σ x := rfl

lemma gaussNF_norm' (x : GaussK p σ) : ‖x‖ = gaussAbs p σ x := rfl

lemma gaussNF_norm (x : GaussK p σ) : ‖x‖ = gaussNormFn p σ x :=
  (gaussNF_norm' p σ x).trans (gaussAbs_apply p σ x)

/-- **The valuation sets `{x | c ≤ w x}` are closed** in the valuation topology. -/
theorem gauss_closed (c : ℤ) :
    @IsClosed (GaussK p σ) (gaussTop p σ) {x | ((c : ℤ) : WithTop ℤ) ≤ gaussVal p σ x} := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have : {x : GaussK p σ | ((c : ℤ) : WithTop ℤ) ≤ gaussVal p σ x} =
      {x | ‖x‖ ≤ (p : ℝ) ^ (-c)} := by
    ext x
    by_cases hx : x = 0
    · subst hx
      change (_ ≤ gaussVal p σ 0) ↔ ‖(0 : GaussK p σ)‖ ≤ _
      rw [_root_.norm_zero, AddValuation.map_zero]
      exact ⟨fun _ => (zpow_pos (by linarith) _).le, fun _ => le_top⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (gaussVal_ne_top p σ hx)
    change (_ ≤ gaussVal p σ x) ↔ ‖x‖ ≤ _
    rw [gaussNF_norm, gaussNormFn_of_val p σ ha.symm, ← ha, WithTop.coe_le_coe,
      zpow_le_zpow_iff_right₀ hp1]
    omega
  rw [this]
  exact isClosed_le continuous_norm continuous_const

/-- `‖algebraMap x‖ = ‖x‖` for `x ∈ ℚ_p`. -/
lemma gaussNormFn_algebraMap (x : ℚ_[p]) :
    gaussNormFn p σ (algebraMap ℚ_[p] (GaussK p σ) x) = ‖x‖ := by
  by_cases h0 : x = 0
  · subst h0
    rw [map_zero, norm_zero]
    rw [gaussNormFn_def]
    simp
  have hne : algebraMap ℚ_[p] (GaussK p σ) x ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ_[p] (GaussK p σ)).injective).2 h0
  have hv : gaussVal p σ (algebraMap ℚ_[p] (GaussK p σ) x) = (x.valuation : WithTop ℤ) := by
    rw [gaussVal_algebraMap, Padic.addValuation.apply h0]
  rw [gaussNormFn_of_val p σ hv, Padic.norm_eq_zpow_neg_valuation h0]

/-- `K` is a normed `ℚ_p`-algebra for the Gauss absolute value. -/
@[instance_reducible] noncomputable def gaussNA : NormedAlgebra ℚ_[p] (GaussK p σ) :=
  { (inferInstance : Algebra ℚ_[p] (GaussK p σ)) with
    norm_smul_le := fun c x => by
      rw [Algebra.smul_def, gaussNF_norm', map_mul, ← gaussNF_norm', ← gaussNF_norm',
        gaussNF_norm p σ (algebraMap ℚ_[p] (GaussK p σ) c), gaussNormFn_algebraMap] }

attribute [local instance] gaussNA

theorem gauss_topAddGroup : @IsTopologicalAddGroup (GaussK p σ) (gaussTop p σ) _ :=
  inferInstance

theorem gauss_continuousSMul :
    @ContinuousSMul ℚ_[p] (GaussK p σ) _ _ (gaussTop p σ) :=
  inferInstance

end Topology

end CatalanCore.Uniform.Content.Generic.UR.GaussField
