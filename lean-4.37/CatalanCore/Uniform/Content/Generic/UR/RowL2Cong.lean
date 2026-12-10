module

public import CatalanCore.Uniform.Content.Generic.UR.LocalForm

@[expose] public section

/-!
# Row L2, part 1: signs, the substitution `u ↦ −u` and the graded congruence calculus on `Bd`

The doubling of row L2 ([ADD] Prop A.1, [MP] M.1) is a statement about the leading (first-order) part of a
class form: the leading part is odd under the mirror `a ↦ M − a`, `u ↦ −u`.  Here `Bd v A f` says that
the coefficient `k` of `f` has valuation `≥ A − k` (so `u` has valuation `1`), and

 `BdC v A f g  :⇔  Bd v (A + 1) (f − g)`

says that `f` and `g` have the same leading part.  `BdC` is compatible with products
(`BdC.mul`, `BdC.prod`, `BdC.pow`).  Contents:

* `sg`: the sign `(−1)^z` of an integer by parity; `negSubHom`: the ring automorphism `u ↦ −u` of
  `K⟦u⟧`; `facPow_neg`: `(u − δ)^o = (−1)^o · (−u + δ)^o`.
* `BdC`, its calculus, and `IntC`: two integral series with all coefficients congruent mod `1`
  (the out-of-class factors, whose leading part is their constant term).
* `Hh`: the harmonic sums, `Hh_cong`: windows with the same `⌊N/p⌋` give the same leading part.
* `readJetU_eq`: `readJetU m wt U Γ = Σ_t wt t · [u^{m−1−t}] (Γ U)`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

/-! ### Signs -/

section Sign

variable {K : Type*} [Field K]

/-- The sign `(−1)^z` of an integer, by parity. -/
def sg (z : ℤ) : K := if z % 2 = 0 then 1 else -1

lemma sg_zero : (sg 0 : K) = 1 := by simp [sg]

lemma sg_mul_self (z : ℤ) : (sg z : K) * sg z = 1 := by
  unfold sg
  split_ifs <;> simp

lemma sg_add (a b : ℤ) : (sg (a + b) : K) = sg a * sg b := by
  unfold sg
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : ¬ (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : ¬ (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

lemma sg_neg (a : ℤ) : (sg (-a) : K) = sg a := by
  unfold sg
  by_cases ha : a % 2 = 0
  · have : (-a) % 2 = 0 := by omega
    simp [ha, this]
  · have : ¬ (-a) % 2 = 0 := by omega
    simp [ha, this]

lemma sg_natCast (n : ℕ) : (sg (n : ℤ) : K) = (-1) ^ n := by
  induction n with
  | zero => simp [sg]
  | succ n ih =>
    rw [Nat.cast_succ, sg_add, ih, pow_succ]
    simp [sg]

lemma sg_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (sg (∑ i ∈ s, f i) : K) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sg_add, ih]

lemma sg_eq_neg_of_odd {a b : ℤ} (h : (a + b) % 2 = 1) : (sg a : K) = - sg b := by
  unfold sg
  by_cases ha : a % 2 = 0
  · have hb : ¬ b % 2 = 0 := by omega
    simp [ha, hb]
  · have hb : b % 2 = 0 := by omega
    simp [ha, hb]

variable {v : AddValuation K (WithTop ℤ)}

lemma v_sg (z : ℤ) : v (sg z : K) = 0 := by
  unfold sg
  split_ifs
  · exact AddValuation.map_one v
  · rw [AddValuation.map_neg]; exact AddValuation.map_one v

lemma v_negone_pow (k : ℕ) : v ((-1 : K) ^ k) = 0 := by
  rw [AddValuation.map_pow, AddValuation.map_neg, AddValuation.map_one, smul_zero]

end Sign

/-! ### The substitution `u ↦ −u` -/

section NegSub

variable {K : Type*} [Field K]

/-- The substitution `u ↦ −u` on power series. -/
def negSub (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun k => (-1 : K) ^ k * PowerSeries.coeff k f

@[simp] lemma coeff_negSub (f : PowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (negSub f) = (-1 : K) ^ k * PowerSeries.coeff k f := by
  simp [negSub]

/-- `u ↦ −u` as a ring homomorphism. -/
def negSubHom : PowerSeries K →+* PowerSeries K where
  toFun := negSub
  map_one' := by
    ext k
    rw [coeff_negSub]
    by_cases hk : k = 0
    · simp [hk]
    · simp [PowerSeries.coeff_one, hk]
  map_mul' f g := by
    ext k
    simp only [coeff_negSub, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := Finset.mem_antidiagonal.mp hx
    rw [← h, pow_add]
    ring
  map_zero' := by
    ext k
    simp
  map_add' f g := by
    ext k
    simp [mul_add]

@[simp] lemma coeff_negSubHom (f : PowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (negSubHom f) = (-1 : K) ^ k * PowerSeries.coeff k f :=
  coeff_negSub f k

lemma negSubHom_X : negSubHom (PowerSeries.X : PowerSeries K) = -PowerSeries.X := by
  ext k
  simp only [coeff_negSubHom, map_neg, PowerSeries.coeff_X]
  by_cases hk : k = 1 <;> simp [hk]

lemma negSubHom_C (a : K) : negSubHom (PowerSeries.C a) = PowerSeries.C a := by
  ext k
  simp only [coeff_negSubHom, PowerSeries.coeff_C]
  by_cases hk : k = 0 <;> simp [hk]

lemma negSubHom_negSubHom (f : PowerSeries K) : negSubHom (negSubHom f) = f := by
  ext k
  simp only [coeff_negSubHom]
  rw [← mul_assoc, ← mul_pow]
  simp

lemma neg_zpow_negSucc (δ : K) (r : ℕ) :
    (-δ) ^ (-((r : ℤ) + 1)) = (-1 : K) ^ (r + 1) * δ ^ (-((r : ℤ) + 1)) := by
  have e : -((r : ℤ) + 1) = -((r + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_pow, mul_inv]
  congr 1
  rw [← inv_pow, inv_neg, inv_one]

lemma facSer_neg (δ : K) : facSer (-δ) = - negSubHom (facSer δ) := by
  ext r
  simp only [facSer, PowerSeries.coeff_mk, map_neg, coeff_negSubHom]
  rw [neg_zpow_negSucc]
  ring

/-- `(u − δ)^o = (−1)^o · (−u + δ)^o`: the factor of the weight at the mirror point. -/
lemma facPow_neg (δ : K) (o : ℤ) :
    facPow (-δ) o = PowerSeries.C (sg o : K) * negSubHom (facPow δ o) := by
  by_cases ho : 0 ≤ o
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ho
    have h1 : facPow (-δ) (n : ℤ) = (PowerSeries.X + PowerSeries.C (-δ)) ^ n := by
      simp [facPow]
    have h2 : facPow δ (n : ℤ) = (PowerSeries.X + PowerSeries.C δ) ^ n := by
      simp [facPow]
    have h3 : (PowerSeries.X + PowerSeries.C (-δ) : PowerSeries K) =
        -(negSubHom (PowerSeries.X + PowerSeries.C δ)) := by
      rw [map_add, negSubHom_X, negSubHom_C, map_neg]
      ring
    rw [h1, h2, h3, neg_pow, map_pow, sg_natCast]
    simp
  · obtain ⟨k, hk'⟩ : ∃ k : ℕ, o = -(k : ℤ) := ⟨(-o).toNat, by omega⟩
    subst hk'
    have hk0 : k ≠ 0 := by
      intro h0
      apply ho
      simp [h0]
    have h1 : facPow (-δ) (-(k : ℤ)) = (facSer (-δ)) ^ k := by
      simp [facPow, hk0]
    have h2 : facPow δ (-(k : ℤ)) = (facSer δ) ^ k := by
      simp [facPow, hk0]
    rw [h1, h2, facSer_neg, neg_pow, map_pow, sg_neg, sg_natCast]
    simp

end NegSub

/-! ### The graded congruence calculus on `Bd` -/

section BdCalc

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma Bd.zero {A : ℤ} : Bd v A (0 : PowerSeries K) := by
  intro k
  simp [AddValuation.map_zero]

lemma Bd.add {A : ℤ} {f g : PowerSeries K} (hf : Bd v A f) (hg : Bd v A g) : Bd v A (f + g) := by
  intro k
  rw [map_add]
  exact le_trans (le_min (hf k) (hg k)) (AddValuation.map_add v _ _)

lemma Bd.neg {A : ℤ} {f : PowerSeries K} (hf : Bd v A f) : Bd v A (-f) := by
  intro k
  rw [map_neg, AddValuation.map_neg]
  exact hf k

lemma Bd.sub {A : ℤ} {f g : PowerSeries K} (hf : Bd v A f) (hg : Bd v A g) : Bd v A (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Bd.negSub {A : ℤ} {f : PowerSeries K} (hf : Bd v A f) : Bd v A (negSubHom f) := by
  intro k
  rw [coeff_negSubHom, AddValuation.map_mul, v_negone_pow, zero_add]
  exact hf k

lemma Bd.const_mul {A : ℤ} {c : K} (hc : v c = 0) {f : PowerSeries K} (hf : Bd v A f) :
    Bd v A (PowerSeries.C c * f) := by
  intro k
  rw [PowerSeries.coeff_C_mul, AddValuation.map_mul, hc, zero_add]
  exact hf k

/-- `f` and `g` have the same leading part at level `A`. -/
def BdC (v : AddValuation K (WithTop ℤ)) (A : ℤ) (f g : PowerSeries K) : Prop :=
  Bd v (A + 1) (f - g)

lemma BdC.refl (A : ℤ) (f : PowerSeries K) : BdC v A f f := by
  unfold BdC
  rw [sub_self]
  exact Bd.zero

lemma BdC.symm {A : ℤ} {f g : PowerSeries K} (h : BdC v A f g) : BdC v A g f := by
  unfold BdC at *
  rw [← neg_sub]
  exact h.neg

lemma BdC.trans {A : ℤ} {f g h : PowerSeries K} (h1 : BdC v A f g) (h2 : BdC v A g h) :
    BdC v A f h := by
  unfold BdC at *
  have : f - h = (f - g) + (g - h) := by ring
  rw [this]
  exact h1.add h2

lemma BdC.mul {A B : ℤ} {f f' g g' : PowerSeries K} (hf : Bd v A f) (hg' : Bd v B g')
    (h1 : BdC v A f f') (h2 : BdC v B g g') : BdC v (A + B) (f * g) (f' * g') := by
  unfold BdC at *
  have e : f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring
  rw [e]
  have h3 : Bd v (A + (B + 1)) (f * (g - g')) := hf.mul h2
  have h4 : Bd v ((A + 1) + B) ((f - f') * g') := h1.mul hg'
  exact (h3.mono (by omega)).add (h4.mono (by omega))

lemma BdC.prod {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries K) (A : ι → ℤ)
    (hf : ∀ i ∈ s, Bd v (A i) (f i)) (hg : ∀ i ∈ s, Bd v (A i) (g i))
    (h : ∀ i ∈ s, BdC v (A i) (f i) (g i)) :
    BdC v (∑ i ∈ s, A i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BdC.refl (v := v) 0 (1 : PowerSeries K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact BdC.mul (hf a (Finset.mem_insert_self _ _))
      (Bd.prod s g A (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
      (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma BdC.pow {A : ℤ} {f g : PowerSeries K} (hf : Bd v A f) (hg : Bd v A g) (h : BdC v A f g)
    (n : ℕ) : BdC v ((n : ℤ) * A) (f ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using (BdC.refl (v := v) 0 (1 : PowerSeries K))
  | succ n ih =>
    have := BdC.mul (hf.pow n) hg ih h
    rw [pow_succ, pow_succ]
    have e : (((n + 1 : ℕ) : ℤ) * A) = (n : ℤ) * A + A := by push_cast; ring
    rw [e]
    exact this

lemma BdC.smul_const {A : ℤ} {f g : PowerSeries K} {c : K} (hc : v c = 0) (h : BdC v A f g) :
    BdC v A (PowerSeries.C c * f) (PowerSeries.C c * g) := by
  unfold BdC at *
  rw [← mul_sub]
  exact h.const_mul hc

/-- An integral series differs from its mirror image by a series of higher order. -/
lemma bdC_negSub_self {f : PowerSeries K} (hf : ∀ k, 0 ≤ v (PowerSeries.coeff k f)) :
    BdC v 0 (negSubHom f) f := by
  unfold BdC
  intro k
  rw [map_sub, coeff_negSubHom]
  by_cases hk : k = 0
  · subst hk
    simp [AddValuation.map_zero]
  · have h1 : 0 ≤ v (((-1 : K) ^ k - 1) * PowerSeries.coeff k f) := by
      rw [AddValuation.map_mul]
      refine add_nonneg ?_ (hf k)
      have := AddValuation.map_sub v ((-1 : K) ^ k) 1
      rw [v_negone_pow, AddValuation.map_one] at this
      exact le_trans (by simp) this
    have : (-1 : K) ^ k * PowerSeries.coeff k f - PowerSeries.coeff k f =
        ((-1 : K) ^ k - 1) * PowerSeries.coeff k f := by ring
    rw [this]
    have h0 : (((0 + 1 - (k : ℤ)) : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by omega)
    exact le_trans h0 (by simpa using h1)

end BdCalc

/-! ### Integral congruence (the out-of-class factors) -/

section IntCong

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- Two integral power series whose difference has all coefficients of valuation `≥ 1`. -/
def IntC (v : AddValuation K (WithTop ℤ)) (f g : PowerSeries K) : Prop :=
  (∀ k, (0 : WithTop ℤ) ≤ v (PowerSeries.coeff k f)) ∧ (∀ k, (0 : WithTop ℤ) ≤ v (PowerSeries.coeff k g)) ∧
    ∀ k, (1 : WithTop ℤ) ≤ v (PowerSeries.coeff k (f - g))

lemma coeff_mul_ge' {f g : PowerSeries K} {A B : WithTop ℤ} (hf : ∀ k, A ≤ v (PowerSeries.coeff k f))
    (hg : ∀ k, B ≤ v (PowerSeries.coeff k g)) (k : ℕ) :
    A + B ≤ v (PowerSeries.coeff k (f * g)) := by
  rw [PowerSeries.coeff_mul]
  refine AddValuation.map_le_sum v fun x _ => ?_
  rw [AddValuation.map_mul]
  exact add_le_add (hf x.1) (hg x.2)

lemma IntC.mul {f f' g g' : PowerSeries K} (h1 : IntC v f f') (h2 : IntC v g g') :
    IntC v (f * g) (f' * g') := by
  obtain ⟨hf, hf', hd⟩ := h1
  obtain ⟨hg, hg', he⟩ := h2
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simpa using coeff_mul_ge' hf hg k
  · simpa using coeff_mul_ge' hf' hg' k
  · have e : f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring
    rw [e, map_add]
    have h3 : (0 : WithTop ℤ) + 1 ≤ v (PowerSeries.coeff k (f * (g - g'))) :=
      coeff_mul_ge' hf he k
    have h4 : (1 : WithTop ℤ) + 0 ≤ v (PowerSeries.coeff k ((f - f') * g')) :=
      coeff_mul_ge' hd hg' k
    simp only [zero_add, add_zero] at h3 h4
    exact le_trans (le_min h3 h4) (AddValuation.map_add v _ _)

lemma IntC.refl {f : PowerSeries K} (h : ∀ k, (0 : WithTop ℤ) ≤ v (PowerSeries.coeff k f)) :
    IntC v f f := by
  refine ⟨h, h, fun k => ?_⟩
  simp [AddValuation.map_zero]

lemma IntC.pow {f g : PowerSeries K} (h : IntC v f g) (n : ℕ) : IntC v (f ^ n) (g ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    refine IntC.refl fun k => ?_
    rw [PowerSeries.coeff_one]
    split_ifs
    · simp [AddValuation.map_one]
    · simp [AddValuation.map_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

lemma v_pow_sub_pow_ge {x y : K} (hx : (0 : WithTop ℤ) ≤ v x) (hy : (0 : WithTop ℤ) ≤ v y)
    (h : (1 : WithTop ℤ) ≤ v (x - y)) (m : ℕ) : (1 : WithTop ℤ) ≤ v (x ^ m - y ^ m) := by
  induction m with
  | zero => simp [AddValuation.map_zero]
  | succ m ih =>
    have e : x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + (x - y) * y ^ m := by ring
    rw [e]
    have h1 : (1 : WithTop ℤ) ≤ v (x * (x ^ m - y ^ m)) := by
      rw [AddValuation.map_mul]
      have := add_le_add hx ih
      rwa [zero_add] at this
    have h2 : (1 : WithTop ℤ) ≤ v ((x - y) * y ^ m) := by
      rw [AddValuation.map_mul, AddValuation.map_pow]
      have h3 : (0 : WithTop ℤ) ≤ m • v y := nsmul_nonneg hy m
      have := add_le_add h h3
      rwa [add_zero] at this
    exact le_trans (le_min h1 h2) (AddValuation.map_add v _ _)

lemma v_ne_zero_of_eq_zero {x : K} (h : v x = 0) : x ≠ 0 := by
  intro hx
  rw [hx, AddValuation.map_zero] at h
  first
    | exact absurd h WithTop.top_ne_zero
    | simp at h

lemma intC_facSer {δ δ' : K} (hδ : v δ = 0) (hδ' : v δ' = 0) (h : (1 : WithTop ℤ) ≤ v (δ - δ')) :
    IntC v (facSer δ) (facSer δ') := by
  have h0 : δ ≠ 0 := v_ne_zero_of_eq_zero hδ
  have h0' : δ' ≠ 0 := v_ne_zero_of_eq_zero hδ'
  have hx : v δ⁻¹ = 0 := by rw [AddValuation.map_inv, hδ]; simp
  have hy : v δ'⁻¹ = 0 := by rw [AddValuation.map_inv, hδ']; simp
  have hxy : (1 : WithTop ℤ) ≤ v (δ⁻¹ - δ'⁻¹) := by
    have e : δ⁻¹ - δ'⁻¹ = δ⁻¹ * δ'⁻¹ * (δ' - δ) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [e, AddValuation.map_mul, AddValuation.map_mul, hx, hy, zero_add, zero_add, ← neg_sub δ δ',
      AddValuation.map_neg]
    exact h
  have hco : ∀ r : ℕ, (-1 : K) ^ r * δ ^ (-((r : ℤ) + 1)) = (-1 : K) ^ r * (δ⁻¹) ^ (r + 1) := by
    intro r
    have : δ ^ (-((r : ℤ) + 1)) = (δ⁻¹) ^ (r + 1) := by
      have e : -((r : ℤ) + 1) = -((r + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, zpow_neg, zpow_natCast, inv_pow]
    rw [this]
  have hco' : ∀ r : ℕ, (-1 : K) ^ r * δ' ^ (-((r : ℤ) + 1)) = (-1 : K) ^ r * (δ'⁻¹) ^ (r + 1) := by
    intro r
    have : δ' ^ (-((r : ℤ) + 1)) = (δ'⁻¹) ^ (r + 1) := by
      have e : -((r : ℤ) + 1) = -((r + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, zpow_neg, zpow_natCast, inv_pow]
    rw [this]
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp only [facSer, PowerSeries.coeff_mk]
    rw [hco, AddValuation.map_mul, v_negone_pow, zero_add, AddValuation.map_pow, hx]
    simp
  · simp only [facSer, PowerSeries.coeff_mk]
    rw [hco', AddValuation.map_mul, v_negone_pow, zero_add, AddValuation.map_pow, hy]
    simp
  · simp only [facSer, map_sub, PowerSeries.coeff_mk]
    rw [hco, hco', ← mul_sub, AddValuation.map_mul, v_negone_pow, zero_add]
    exact v_pow_sub_pow_ge (le_of_eq hx.symm) (le_of_eq hy.symm) hxy (k + 1)

lemma intC_lin {δ δ' : K} (hδ : (0 : WithTop ℤ) ≤ v δ) (hδ' : (0 : WithTop ℤ) ≤ v δ')
    (h : (1 : WithTop ℤ) ≤ v (δ - δ')) :
    IntC v (PowerSeries.X + PowerSeries.C δ) (PowerSeries.X + PowerSeries.C δ') := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
    by_cases h0 : k = 0
    · subst h0; simpa using hδ
    · by_cases h1 : k = 1
      · subst h1; simp [AddValuation.map_one]
      · simp [h0, h1, AddValuation.map_zero]
  · rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
    by_cases h0 : k = 0
    · subst h0; simpa using hδ'
    · by_cases h1 : k = 1
      · subst h1; simp [AddValuation.map_one]
      · simp [h0, h1, AddValuation.map_zero]
  · have e : (PowerSeries.X + PowerSeries.C δ) - (PowerSeries.X + PowerSeries.C δ') =
        PowerSeries.C (δ - δ') := by
      rw [map_sub]; ring
    rw [e, PowerSeries.coeff_C]
    by_cases h0 : k = 0
    · subst h0; simpa using h
    · simp [h0, AddValuation.map_zero]

/-- The factors `(u + δ)^o` and `(u + δ')^o` of units that agree mod `1` are congruent mod `1`. -/
lemma intC_facPow {δ δ' : K} (hδ : v δ = 0) (hδ' : v δ' = 0) (h : (1 : WithTop ℤ) ≤ v (δ - δ'))
    (o : ℤ) : IntC v (facPow δ o) (facPow δ' o) := by
  unfold facPow
  split_ifs with ho
  · exact (intC_lin (le_of_eq hδ.symm) (le_of_eq hδ'.symm) h).pow _
  · exact (intC_facSer hδ hδ' h).pow _

lemma bdC_of_intC {f g : PowerSeries K} (h : IntC v f g) : BdC v 0 f g := by
  unfold BdC
  intro k
  have h0 : (((0 + 1 - (k : ℤ)) : ℤ) : WithTop ℤ) ≤ ((1 : ℤ) : WithTop ℤ) :=
    WithTop.coe_le_coe.mpr (by omega)
  exact le_trans h0 (by simpa using h.2.2 k)

lemma intC_coeff_nonneg_facPow {δ : K} (hδ : v δ = 0) (o : ℤ) (k : ℕ) :
    (0 : WithTop ℤ) ≤ v (PowerSeries.coeff k (facPow δ o)) :=
  (intC_facPow hδ hδ (by simp [sub_self, AddValuation.map_zero]) o).1 k

end IntCong

/-! ### Harmonic sums: windows with the same `⌊N/p⌋` have the same leading part -/

section Harmonic

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The harmonic sum `Σ_{i=1}^{N} i^{-s}`. -/
def Hh (N s : ℕ) : K := ∑ i ∈ Finset.Icc 1 N, ((i : ℤ) : K) ^ (-(s : ℤ))

lemma hrat_one {c : ℤ → K} (hc : ∀ k, c k = 1) (a : ℤ) (N s : ℕ) : hrat c a N s = Hh N s := by
  unfold hrat Hh
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, one_mul]

lemma Hh_cong_le {p : ℕ} (hv : PAdicVal v p) {N N' : ℕ} (hN : N / p = N' / p) (hNN' : N ≤ N')
    {s : ℕ} (hs : 1 ≤ s) :
    ((-(s : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ v (Hh N' s - (Hh N s : K)) := by
  have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
    intro n
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsplit : (Hh N' s : K) = Hh N s + ∑ i ∈ Finset.Ioc N N', ((i : ℤ) : K) ^ (-(s : ℤ)) := by
    unfold Hh
    rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) hNN']
  rw [hsplit, add_sub_cancel_left]
  refine AddValuation.map_le_sum v fun i hi => ?_
  have hi' := Finset.mem_Ioc.mp hi
  have hndvd : ¬ p ∣ i := by
    rintro ⟨q, rfl⟩
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · subst hp0
      omega
    · have h1 : N / p < q := (Nat.div_lt_iff_lt_mul hp0).mpr (by rw [mul_comm q p]; exact hi'.1)
      have h2 : q ≤ N' / p := (Nat.le_div_iff_mul_le hp0).mpr (by rw [mul_comm q p]; exact hi'.2)
      rw [hN] at h1
      exact absurd h2 (not_le.mpr h1)
  have hpos : 0 < i := by omega
  have hmult : multiplicity p i = 0 := multiplicity_eq_zero_of_not_dvd hndvd
  have hvi : v ((i : ℤ) : K) = ((0 : ℤ) : WithTop ℤ) := by
    have := hv.nat i hpos
    rw [hmult] at this
    rw [Int.cast_natCast]
    simpa using this
  have := v_zpow_of hvi (-(s : ℤ))
  rw [this]
  exact WithTop.coe_le_coe.mpr (by omega)

lemma Hh_cong {p : ℕ} (hv : PAdicVal v p) {N N' : ℕ} (hN : N / p = N' / p) {s : ℕ} (hs : 1 ≤ s) :
    ((-(s : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ v ((Hh N' s : K) - Hh N s) := by
  rcases le_total N N' with h | h
  · exact Hh_cong_le hv hN h hs
  · have := Hh_cong_le hv hN.symm h hs
    rw [← neg_sub, AddValuation.map_neg]
    exact this

end Harmonic

/-! ### `readJetU` as a sum of coefficients -/

section ReadJet

variable {K : Type*} [Field K]

lemma readJetU_eq (m : ℕ) (wt : ℕ → K) (U Γ : PowerSeries K) :
    readJetU m wt U Γ = ∑ t ∈ Finset.range m, wt t * PowerSeries.coeff (m - 1 - t) (Γ * U) := by
  rw [readJetU_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [PowerSeries.coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end ReadJet

end

end CatalanCore.Uniform.Content.Generic.UR
