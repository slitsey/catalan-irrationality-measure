module

public import CatalanCore.Uniform.Content.Generic.UR.Classes
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-!
# The normaliser of a point form (Theorem UR step 7, ledger entry C43)

Formal counterpart of `N9-CONTENT-UNIVERSAL-SCHEMA-2026-11-24` §1 (S5), §3 (R4) and §4 step 7
("v_p of explicit factorial products is exact (Legendre), giving φ_norm"), of `norm_affine`/`Fint`/
`norm_DS` in `readoff/universal/reader.py`, and of (IR7) of `N9-CONTENT-INTEGRAL-READER-2026-11-23`.

A normaliser point (`NormPoint`, S5) is a product of factorials at the scale `n`:

* `fact (N, c)`: `((N n)!)^(c n)`;
* `basis (σ, b)`: `(∏_{i < h} (σ i)!)^b` with `h = H n` rows;
* `basisEndpoint (N, c)`: `(∏_{i < N n/2} (2 i)!)^c` (the shifted endpoints; read from the code).

Every point is a product `∏_{i < rows} (arg i)!` raised to the exponent `expo`.

* `PointForm.normNum P n`: the normaliser `N(n) ∈ ℚ` (integer exponents).
* `padicValRat_normNum` (N1): `v_p(N(n)) = normVal P n p` at every prime and every `n`.
* `normVal_legendre` (N2): `normVal` in Legendre's form.
* `normVal_close`, `normVal_eq_of_fact` (N3): for `p² > L n` (all higher Legendre terms vanish) and
  `x = p/n`, `v_p(N(n)) = n·φ_norm(x) + O(1/x)`, with `φ_norm(x) = Σ c ⌊N/x⌋ + Σ (c/σ) F(σ H, x)`
  (exact for the `fact` points).
* `qT_eq_of_no_normBreaks`, `phiNorm_eq_aff` (N4): `φ_norm` is affine on every `x`-interval free of the
  breakpoints `normBreaks` (`x = D/m`, `D` a position), the same shape as the structural breakpoints of
  `UR/Classes` (`normBreaks_subset_breaks`, N5).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

/-! ### The normaliser and its valuation -/

/-- The valuation `Σ_{i<h} v_p((m i)!)`. -/
noncomputable def vsum (p h : ℕ) (m : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range h, multiplicity p (m i).factorial

namespace NormPoint

/-- The number of factorials of a point at the scale `n`. -/
def rows (H : ℚ) (n : ℕ) (np : NormPoint) : ℕ :=
  match np.kind with
  | .fact => 1
  | .basis => ⌊H * n⌋₊
  | .basisEndpoint => ⌊np.N * n / 2⌋₊

/-- The `i`-th factorial argument. -/
def arg (n : ℕ) (np : NormPoint) (i : ℕ) : ℕ :=
  match np.kind with
  | .fact => ⌊np.N * n⌋₊
  | .basis => ⌊np.N * i⌋₊
  | .basisEndpoint => ⌊(2 : ℚ) * i⌋₊

/-- The exponent of the product of factorials. -/
def expo (n : ℕ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .fact => np.c * n
  | _ => np.c

/-- The product of the factorials of the point. -/
def factor (H : ℚ) (n : ℕ) (np : NormPoint) : ℚ :=
  ∏ i ∈ Finset.range (np.rows H n), ((np.arg n i).factorial : ℚ)

/-- `v_p` of the point: `expo · Σ_i v_p((arg i)!)`. -/
noncomputable def val (H : ℚ) (n p : ℕ) (np : NormPoint) : ℚ :=
  np.expo n * (vsum p (np.rows H n) (np.arg n) : ℚ)

end NormPoint

/-- The normaliser `N(n)` of a point form (integer exponents `⌊expo⌋`; the exponents are integers
under the hypothesis of `padicValRat_normNum`). -/
def PointForm.normNum (P : PointForm) (n : ℕ) : ℚ :=
  (P.norm.map fun np => np.factor P.H n ^ (np.expo n).num).prod

/-- `v_p(N(n))` as the sum over the normaliser points. -/
noncomputable def PointForm.normVal (P : PointForm) (n p : ℕ) : ℚ :=
  (P.norm.map fun np => np.val P.H n p).sum

/-! ### N1: the valuation is exact -/

lemma padicValRat_prod_factorial {p : ℕ} [Fact p.Prime] (h : ℕ) (m : ℕ → ℕ) :
    padicValRat p (∏ i ∈ Finset.range h, ((m i).factorial : ℚ)) = (vsum p h m : ℤ) := by
  induction h with
  | zero => simp [vsum]
  | succ k ih =>
    have h1 : (∏ i ∈ Finset.range k, ((m i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (((m k).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.prod_range_succ, padicValRat.mul h1 h2, ih, padicValRat.of_nat]
    simp only [vsum, Finset.sum_range_succ]
    push_cast
    ring

lemma factor_zpow_ne_zero (H : ℚ) (n : ℕ) (np : NormPoint) (e : ℤ) :
    np.factor H n ^ e ≠ 0 := by
  refine zpow_ne_zero _ ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

lemma padicValRat_point {p : ℕ} [Fact p.Prime] (H : ℚ) (n : ℕ) (np : NormPoint)
    (hint : (np.expo n).den = 1) :
    ((padicValRat p (np.factor H n ^ (np.expo n).num) : ℤ) : ℚ) = np.val H n p := by
  rw [padicValRat.zpow, NormPoint.factor, padicValRat_prod_factorial]
  have h1 : (((np.expo n).num : ℤ) : ℚ) = np.expo n := Rat.intCast_num_of_den_eq_one hint
  unfold NormPoint.val
  rw [Int.cast_mul, h1, Int.cast_natCast]

lemma padicValRat_list {p : ℕ} [Fact p.Prime] (H : ℚ) (n : ℕ) (L : List NormPoint)
    (hint : ∀ np ∈ L, (np.expo n).den = 1) :
    ((padicValRat p ((L.map fun np => np.factor H n ^ (np.expo n).num).prod) : ℤ) : ℚ) =
      (L.map fun np => np.val H n p).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hL : ∀ np ∈ L, (np.expo n).den = 1 := fun np hnp => hint np (by simp [hnp])
    have hne : ((L.map fun np => np.factor H n ^ (np.expo n).num).prod) ≠ 0 := by
      refine List.prod_ne_zero (fun h0 => ?_)
      obtain ⟨np, _, he⟩ := List.mem_map.mp h0
      exact factor_zpow_ne_zero H n np _ he
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [padicValRat.mul (factor_zpow_ne_zero H n a _) hne]
    push_cast
    rw [ih hL, padicValRat_point H n a (hint a (by simp))]

/-- **N1.** The `p`-adic valuation of the normaliser is exact, at every prime `p` and every `n`:
`v_p(N(n)) = Σ_np expo · Σ_i v_p((arg i)!)`.  The hypothesis is that the exponents are integers (so
that `N(n)` is a rational number). -/
theorem padicValRat_normNum {p : ℕ} [Fact p.Prime] (P : PointForm) (n : ℕ)
    (hint : ∀ np ∈ P.norm, (np.expo n).den = 1) :
    ((padicValRat p (P.normNum n) : ℤ) : ℚ) = P.normVal n p :=
  padicValRat_list P.H n P.norm hint

/-! ### N2: Legendre's formula -/

/-- Legendre for a block of factorials with the individual cut-offs `log_p (m i) + 1`. -/
lemma vsum_legendre_all {p : ℕ} [Fact p.Prime] (h : ℕ) (m : ℕ → ℕ) :
    vsum p h m =
      ∑ i ∈ Finset.range h, ∑ j ∈ Finset.Ico 1 (Nat.log p (m i) + 1), m i / p ^ j := by
  unfold vsum
  refine Finset.sum_congr rfl fun i _ => ?_
  exact multiplicity_factorial (Nat.lt_succ_self _)

/-- Legendre for a block of factorials with a common cut-off `b > log_p (m i)`. -/
lemma vsum_legendre {p : ℕ} [Fact p.Prime] (h : ℕ) (m : ℕ → ℕ) {b : ℕ}
    (hb : ∀ i < h, Nat.log p (m i) < b) :
    vsum p h m = ∑ j ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range h, m i / p ^ j := by
  unfold vsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact multiplicity_factorial (hb i (Finset.mem_range.mp hi))

/-- The higher Legendre terms vanish when every argument is `< p²`. -/
lemma vsum_two {p : ℕ} [hp : Fact p.Prime] (h : ℕ) (m : ℕ → ℕ) (hm : ∀ i < h, m i < p ^ 2) :
    vsum p h m = ∑ i ∈ Finset.range h, m i / p := by
  unfold vsum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hlog : Nat.log p (m i) < 2 := by
    by_cases h0 : m i = 0
    · rw [h0]; simp
    · exact Nat.log_lt_of_lt_pow h0 (hm i hi')
  rw [multiplicity_factorial hlog]
  have e : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  rw [e, Finset.sum_singleton, pow_one]

/-- **N2.** `normVal` in Legendre's form: `Σ_np expo · Σ_i Σ_{j=1}^{log_p(arg i)} ⌊arg i / p^j⌋`. -/
theorem normVal_legendre {p : ℕ} [Fact p.Prime] (P : PointForm) (n : ℕ) :
    P.normVal n p = (P.norm.map fun np => np.expo n *
      ((∑ i ∈ Finset.range (np.rows P.H n), ∑ j ∈ Finset.Ico 1 (Nat.log p (np.arg n i) + 1),
        np.arg n i / p ^ j : ℕ) : ℚ)).sum := by
  unfold PointForm.normVal
  congr 1
  refine List.map_congr_left fun np _ => ?_
  unfold NormPoint.val
  rw [vsum_legendre_all]

/-- N1 and N2 together: `v_p(N(n))` is the Legendre sum, at every prime. -/
theorem padicValRat_normNum_legendre {p : ℕ} [Fact p.Prime] (P : PointForm) (n : ℕ)
    (hint : ∀ np ∈ P.norm, (np.expo n).den = 1) :
    ((padicValRat p (P.normNum n) : ℤ) : ℚ) = (P.norm.map fun np => np.expo n *
      ((∑ i ∈ Finset.range (np.rows P.H n), ∑ j ∈ Finset.Ico 1 (Nat.log p (np.arg n i) + 1),
        np.arg n i / p ^ j : ℕ) : ℚ)).sum := by
  rw [padicValRat_normNum P n hint, normVal_legendre]

/-! ### The closed form φ_norm(x) -/

/-- `F(a, x) = ∫₀^a ⌊t/x⌋ dt = m a − x m(m+1)/2`, `m = ⌊a/x⌋` (`Fint` of `reader.py`). -/
def Fint (a x : ℚ) : ℚ := (qT a x : ℚ) * a - x * (qT a x : ℚ) * ((qT a x : ℚ) + 1) / 2

namespace NormPoint

/-- The position of the point (the numerator of its breakpoints `D/m`; `norm_DS`): `N`, `N H`, `N`. -/
def pos (H : ℚ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .basis => np.N * H
  | _ => np.N

/-- The continuum value `φ` of the point at `x`: `c ⌊N/x⌋`, `(c/N) F(N H, x)`, `(c/2) F(N, x)`. -/
def phi (H x : ℚ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .fact => np.c * (qT np.N x : ℚ)
  | .basis => np.c / np.N * Fint (np.N * H) x
  | .basisEndpoint => np.c / 2 * Fint np.N x

/-- The error of the continuum value: zero for `fact`, `|c| ⌊pos/x⌋` for the sum points. -/
def err (H x : ℚ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .fact => 0
  | _ => |np.c| * (qT (np.pos H) x : ℚ)

/-- The data conditions of a point at the scale `n` (the matrix size `H n` and the number of
endpoint rows `N n / 2` are integers). -/
def WF (H : ℚ) (n : ℕ) (np : NormPoint) : Prop :=
  match np.kind with
  | .fact => 0 ≤ np.N
  | .basis => 0 < np.N ∧ ((⌊H * n⌋₊ : ℕ) : ℚ) = H * n
  | .basisEndpoint => 0 < np.N ∧ ((⌊np.N * n / 2⌋₊ : ℕ) : ℚ) = np.N * n / 2

end NormPoint

/-- `φ_norm(x) = Σ c ⌊N/x⌋ + Σ (c/σ) F(σ H, x) + Σ (c/2) F(N, x)` (R4). -/
def PointForm.phiNorm (P : PointForm) (x : ℚ) : ℚ := (P.norm.map fun np => np.phi P.H x).sum

/-- The error bound of `normVal_close`. -/
def PointForm.normErr (P : PointForm) (x : ℚ) : ℚ := (P.norm.map fun np => np.err P.H x).sum

section Kinds

variable {np : NormPoint} {H : ℚ} {n : ℕ}

lemma rows_fact (hk : np.kind = .fact) : np.rows H n = 1 := by simp [NormPoint.rows, hk]
lemma arg_fact (hk : np.kind = .fact) (i : ℕ) : np.arg n i = ⌊np.N * n⌋₊ := by
  simp [NormPoint.arg, hk]
lemma expo_fact (hk : np.kind = .fact) : np.expo n = np.c * n := by simp [NormPoint.expo, hk]
lemma rows_basis (hk : np.kind = .basis) : np.rows H n = ⌊H * n⌋₊ := by simp [NormPoint.rows, hk]
lemma arg_basis (hk : np.kind = .basis) (i : ℕ) : np.arg n i = ⌊np.N * i⌋₊ := by
  simp [NormPoint.arg, hk]
lemma expo_basis (hk : np.kind = .basis) : np.expo n = np.c := by simp [NormPoint.expo, hk]
lemma rows_endpoint (hk : np.kind = .basisEndpoint) : np.rows H n = ⌊np.N * n / 2⌋₊ := by
  simp [NormPoint.rows, hk]
lemma arg_endpoint (hk : np.kind = .basisEndpoint) (i : ℕ) :
    np.arg n i = ⌊(2 : ℚ) * i⌋₊ := by
  simp [NormPoint.arg, hk]
lemma expo_endpoint (hk : np.kind = .basisEndpoint) : np.expo n = np.c := by
  simp [NormPoint.expo, hk]

end Kinds

/-! ### The `fact` points -/

/-- A `fact` point, exactly: `v_p = c n ⌊N/x⌋` for `x = p/n`, when `N n < p²`. -/
theorem val_fact {p : ℕ} [Fact p.Prime] (H : ℚ) {n : ℕ} (_hn : 0 < n) {np : NormPoint}
    (hk : np.kind = .fact) (hN : 0 ≤ np.N) (hr : np.N * n < (p : ℚ) ^ 2) :
    np.val H n p = np.c * n * (qT np.N ((p : ℚ) / n) : ℚ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnN : 0 ≤ np.N * n := mul_nonneg hN (Nat.cast_nonneg n)
  have hlt : np.arg n 0 < p ^ 2 := by
    rw [arg_fact hk]
    refine (Nat.floor_lt hnN).mpr ?_
    push_cast
    exact hr
  have hv : vsum p (np.rows H n) (np.arg n) = ⌊np.N * n⌋₊ / p := by
    rw [rows_fact hk, vsum_two (p := p) 1 (np.arg n) (fun i hi => by
        have : i = 0 := by omega
        subst this; exact hlt)]
    simp [arg_fact hk]
  have hx : (qT np.N ((p : ℚ) / n)) = ((⌊np.N * n / p⌋₊ : ℕ) : ℤ) := by
    unfold qT
    rw [Int.natCast_floor_eq_floor (div_nonneg hnN (Nat.cast_nonneg p))]
    congr 1
    exact div_div_eq_mul_div _ _ _
  have hfl : ⌊np.N * n⌋₊ / p = ⌊np.N * n / p⌋₊ := (Nat.floor_div_natCast _ _).symm
  unfold NormPoint.val
  rw [hv, expo_fact hk, hfl, hx]
  simp

/-! ### The sum points: an exact count and the continuum -/

/-- `Σ_{i<h} ⌊σ i⌋ / p`: the Legendre sum of a block `(σ i)!`, `i < h`, below `p²`. -/
def bsum (σ : ℚ) (p h : ℕ) : ℕ := ∑ i ∈ Finset.range h, ⌊σ * i⌋₊ / p

lemma count_swap (p : ℕ) (hp : 0 < p) (h K : ℕ) (a : ℕ → ℕ) (hK : ∀ i < h, a i / p ≤ K) :
    ∑ i ∈ Finset.range h, a i / p =
      ∑ m ∈ Finset.range K, ((Finset.range h).filter fun i : ℕ => (m + 1) * p ≤ a i).card := by
  have key : ∀ i ∈ Finset.range h,
      a i / p = ((Finset.range K).filter fun m => (m + 1) * p ≤ a i).card := by
    intro i hi
    have hfil : (Finset.range K).filter (fun m => (m + 1) * p ≤ a i) = Finset.range (a i / p) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2⟩
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hp).mpr h2)
      · intro h1
        refine ⟨lt_of_lt_of_le h1 (hK i (Finset.mem_range.mp hi)), ?_⟩
        exact (Nat.le_div_iff_mul_le hp).mp (Nat.succ_le_of_lt h1)
    rw [hfil, Finset.card_range]
  rw [Finset.sum_congr rfl key]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma card_filter_floor {σ : ℚ} (hσ : 0 < σ) (p h m : ℕ) :
    ((Finset.range h).filter fun i : ℕ => (m + 1) * p ≤ ⌊σ * i⌋₊).card =
      h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ := by
  have hfil : (Finset.range h).filter (fun i : ℕ => (m + 1) * p ≤ ⌊σ * i⌋₊) =
      Finset.Ico ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ h := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have h0 : (0 : ℚ) ≤ σ * i := by positivity
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rw [Nat.ceil_le, div_le_iff₀ hσ]
      have := (Nat.le_floor_iff h0).mp h2
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rw [Nat.ceil_le, div_le_iff₀ hσ] at h1
      exact (Nat.le_floor_iff h0).mpr (by linarith)
  rw [hfil, Nat.card_Ico]

/-- The exact count: `Σ_{i<h} ⌊σ i⌋/p = Σ_{m<K} (h − ⌈(m+1) p/σ⌉)`, `K = ⌊σ h⌋/p`. -/
theorem bsum_exact {σ : ℚ} (hσ : 0 < σ) {p : ℕ} (hp : 0 < p) (h : ℕ) :
    bsum σ p h =
      ∑ m ∈ Finset.range (⌊σ * h⌋₊ / p), (h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊) := by
  unfold bsum
  refine (count_swap p hp h (⌊σ * h⌋₊ / p) (fun i => ⌊σ * (i : ℚ)⌋₊) ?_).trans ?_
  · intro i hi
    have hi' : (i : ℚ) ≤ h := by exact_mod_cast hi.le
    exact Nat.div_le_div_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hi' hσ.le))
  · exact Finset.sum_congr rfl fun m _ => card_filter_floor hσ p h m

lemma sum_range_succ_cast (K : ℕ) :
    ∑ m ∈ Finset.range K, ((m : ℚ) + 1) = K * (K + 1) / 2 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma cont_sum (σ : ℚ) (p h K : ℕ) :
    ∑ m ∈ Finset.range K, ((h : ℚ) - ((m : ℚ) + 1) * p / σ) =
      K * h - p / σ * (K * (K + 1) / 2) := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ m ∈ Finset.range K, ((m : ℚ) + 1) * p / σ =
      p / σ * ∑ m ∈ Finset.range K, ((m : ℚ) + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, sum_range_succ_cast]
  simp

lemma qT_eq_K {σ H : ℚ} (hσ : 0 < σ) {p n h : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hh : (h : ℚ) = H * n) :
    qT (σ * H) ((p : ℚ) / n) = ((⌊σ * h⌋₊ / p : ℕ) : ℤ) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 : (0 : ℚ) ≤ σ * h / p := by positivity
  have e : σ * H / ((p : ℚ) / n) = σ * h / p := by
    rw [hh, div_div_eq_mul_div]; ring
  unfold qT
  rw [e, ← Nat.floor_div_natCast, Int.natCast_floor_eq_floor h0]

/-- The continuum value of a sum block: `(n/σ) F(σ H, p/n) = K h − (p/σ) K (K+1)/2`. -/
theorem cont_eq {σ H : ℚ} (hσ : 0 < σ) {p n h : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hh : (h : ℚ) = H * n) :
    (n : ℚ) / σ * Fint (σ * H) ((p : ℚ) / n) =
      ∑ m ∈ Finset.range (⌊σ * h⌋₊ / p), ((h : ℚ) - ((m : ℚ) + 1) * p / σ) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [cont_sum]
  unfold Fint
  rw [qT_eq_K hσ hp hn hh]
  generalize ⌊σ * h⌋₊ / p = K
  have hH : H = h / n := by field_simp; linarith
  rw [hH, Int.cast_natCast]
  field_simp

lemma term_bounds {σ : ℚ} (hσ : 0 < σ) (p h m : ℕ) (hm : (((m + 1) * p : ℕ) : ℚ) ≤ σ * h) :
    ((h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ : ℕ) : ℚ) ≤ (h : ℚ) - ((m : ℚ) + 1) * p / σ ∧
    (h : ℚ) - ((m : ℚ) + 1) * p / σ ≤ ((h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ : ℕ) : ℚ) + 1 := by
  have ht : (((m + 1) * p : ℕ) : ℚ) / σ = ((m : ℚ) + 1) * p / σ := by push_cast; ring
  have ht0 : (0 : ℚ) ≤ (((m + 1) * p : ℕ) : ℚ) / σ := by positivity
  have hth : (((m + 1) * p : ℕ) : ℚ) / σ ≤ h := by
    rw [div_le_iff₀ hσ]; linarith
  have hc : ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ ≤ h := Nat.ceil_le.mpr hth
  rw [Nat.cast_sub hc, ← ht]
  have h1 := Nat.le_ceil ((((m + 1) * p : ℕ) : ℚ) / σ)
  have h2 := Nat.ceil_lt_add_one ht0
  constructor <;> linarith

/-- The sum block against its continuum value: `bsum ≤ (n/σ) F(σ H, x) ≤ bsum + ⌊σ H/x⌋`. -/
theorem bsum_close {σ H : ℚ} (hσ : 0 < σ) {p n h : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hh : (h : ℚ) = H * n) :
    (bsum σ p h : ℚ) ≤ (n : ℚ) / σ * Fint (σ * H) ((p : ℚ) / n) ∧
    (n : ℚ) / σ * Fint (σ * H) ((p : ℚ) / n) ≤
      (bsum σ p h : ℚ) + (qT (σ * H) ((p : ℚ) / n) : ℚ) := by
  rw [cont_eq hσ hp hn hh, qT_eq_K hσ hp hn hh, bsum_exact hσ hp, Nat.cast_sum, Int.cast_natCast]
  have hterm : ∀ m ∈ Finset.range (⌊σ * h⌋₊ / p),
      ((h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ : ℕ) : ℚ) ≤ (h : ℚ) - ((m : ℚ) + 1) * p / σ ∧
      (h : ℚ) - ((m : ℚ) + 1) * p / σ ≤ ((h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ : ℕ) : ℚ) + 1 := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    have h1 : (m + 1) * p ≤ ⌊σ * h⌋₊ :=
      (Nat.le_div_iff_mul_le hp).mp (Nat.succ_le_of_lt hm')
    have h2 : (((m + 1) * p : ℕ) : ℚ) ≤ ⌊σ * h⌋₊ := by exact_mod_cast h1
    have h3 : ((⌊σ * h⌋₊ : ℕ) : ℚ) ≤ σ * h := Nat.floor_le (by positivity)
    exact term_bounds hσ p h m (le_trans h2 h3)
  constructor
  · exact Finset.sum_le_sum fun m hm => (hterm m hm).1
  · have : ∑ m ∈ Finset.range (⌊σ * h⌋₊ / p), ((h : ℚ) - ((m : ℚ) + 1) * p / σ) ≤
        ∑ m ∈ Finset.range (⌊σ * h⌋₊ / p),
          (((h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ : ℕ) : ℚ) + 1) :=
      Finset.sum_le_sum fun m hm => (hterm m hm).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact this

/-! ### The sum points: their valuation -/

/-- A `basis` point: `v_p = c · bsum` when `N H n < p²`. -/
theorem val_basis {p : ℕ} [Fact p.Prime] (H : ℚ) {n : ℕ} {np : NormPoint}
    (hk : np.kind = .basis) (hN : 0 < np.N) (hh : ((⌊H * n⌋₊ : ℕ) : ℚ) = H * n)
    (hr : np.N * H * n < (p : ℚ) ^ 2) :
    np.val H n p = np.c * (bsum np.N p ⌊H * n⌋₊ : ℚ) := by
  have hlt : ∀ i < np.rows H n, np.arg n i < p ^ 2 := by
    intro i hi
    rw [rows_basis hk] at hi
    rw [arg_basis hk]
    have hi' : (i : ℚ) < ⌊H * n⌋₊ := by exact_mod_cast hi
    rw [hh] at hi'
    have hnn : 0 ≤ np.N * i := by positivity
    refine (Nat.floor_lt hnn).mpr ?_
    push_cast
    nlinarith
  unfold NormPoint.val
  rw [vsum_two _ _ hlt, expo_basis hk, rows_basis hk]
  simp only [arg_basis hk, bsum]

/-- An `basisEndpoint` point: `v_p = c · bsum 2` when `N n < p²`. -/
theorem val_endpoint {p : ℕ} [Fact p.Prime] (H : ℚ) {n : ℕ} {np : NormPoint}
    (hk : np.kind = .basisEndpoint) (_hN : 0 < np.N)
    (hh : ((⌊np.N * n / 2⌋₊ : ℕ) : ℚ) = np.N * n / 2) (hr : np.N * n < (p : ℚ) ^ 2) :
    np.val H n p = np.c * (bsum 2 p ⌊np.N * n / 2⌋₊ : ℚ) := by
  have hlt : ∀ i < np.rows H n, np.arg n i < p ^ 2 := by
    intro i hi
    rw [rows_endpoint hk] at hi
    rw [arg_endpoint hk]
    have hi' : (i : ℚ) < ⌊np.N * n / 2⌋₊ := by exact_mod_cast hi
    rw [hh] at hi'
    have hnn : (0 : ℚ) ≤ 2 * i := by positivity
    refine (Nat.floor_lt hnn).mpr ?_
    push_cast
    linarith
  unfold NormPoint.val
  rw [vsum_two _ _ hlt, expo_endpoint hk, rows_endpoint hk]
  simp only [arg_endpoint hk, bsum]

/-! ### N3: the valuation of a point against its continuum value -/

lemma pos_fact (H : ℚ) {np : NormPoint} (hk : np.kind = .fact) : np.pos H = np.N := by
  simp [NormPoint.pos, hk]
lemma pos_basis (H : ℚ) {np : NormPoint} (hk : np.kind = .basis) : np.pos H = np.N * H := by
  simp [NormPoint.pos, hk]
lemma pos_endpoint (H : ℚ) {np : NormPoint} (hk : np.kind = .basisEndpoint) : np.pos H = np.N := by
  simp [NormPoint.pos, hk]

/-- One point: `|v_p − n φ(x)| ≤ err(x)`, and `v_p = n φ(x)` for a `fact` point. -/
theorem val_close {p : ℕ} [Fact p.Prime] (H : ℚ) {n : ℕ} (hn : 0 < n) {np : NormPoint}
    (hwf : np.WF H n) (hr : np.pos H * n < (p : ℚ) ^ 2) :
    |np.val H n p - n * np.phi H ((p : ℚ) / n)| ≤ np.err H ((p : ℚ) / n) ∧
      (np.kind = .fact → np.val H n p = n * np.phi H ((p : ℚ) / n)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  cases hk : np.kind with
  | fact =>
    have hN : 0 ≤ np.N := by simpa [NormPoint.WF, hk] using hwf
    rw [pos_fact H hk] at hr
    have hv := val_fact (p := p) H hn hk hN hr
    have hphi : np.phi H ((p : ℚ) / n) = np.c * (qT np.N ((p : ℚ) / n) : ℚ) := by
      simp [NormPoint.phi, hk]
    have : np.val H n p = n * np.phi H ((p : ℚ) / n) := by rw [hv, hphi]; ring
    refine ⟨?_, fun _ => this⟩
    rw [this]; simp [NormPoint.err, hk]
  | basis =>
    obtain ⟨hN, hh⟩ : 0 < np.N ∧ ((⌊H * n⌋₊ : ℕ) : ℚ) = H * n := by
      simpa [NormPoint.WF, hk] using hwf
    rw [pos_basis H hk] at hr
    have hv := val_basis (p := p) H hk hN hh hr
    obtain ⟨b1, b2⟩ := bsum_close hN hp hn hh
    have hphi : (n : ℚ) * np.phi H ((p : ℚ) / n) =
        np.c * ((n : ℚ) / np.N * Fint (np.N * H) ((p : ℚ) / n)) := by
      simp only [NormPoint.phi, hk]; field_simp
    have herr : np.err H ((p : ℚ) / n) = |np.c| * (qT (np.N * H) ((p : ℚ) / n) : ℚ) := by
      simp [NormPoint.err, hk, pos_basis H hk]
    refine ⟨?_, fun h => by simp [hk] at h⟩
    rw [hv, hphi, herr, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  | basisEndpoint =>
    obtain ⟨hN, hh⟩ : 0 < np.N ∧ ((⌊np.N * n / 2⌋₊ : ℕ) : ℚ) = np.N * n / 2 := by
      simpa [NormPoint.WF, hk] using hwf
    rw [pos_endpoint H hk] at hr
    have hv := val_endpoint (p := p) H hk hN hh hr
    have hh' : ((⌊np.N * n / 2⌋₊ : ℕ) : ℚ) = (np.N / 2) * n := by rw [hh]; ring
    obtain ⟨b1, b2⟩ := bsum_close (σ := 2) (H := np.N / 2) (by norm_num) hp hn hh'
    have h2 : (2 : ℚ) * (np.N / 2) = np.N := by ring
    rw [h2] at b1 b2
    have hphi : (n : ℚ) * np.phi H ((p : ℚ) / n) =
        np.c * ((n : ℚ) / 2 * Fint np.N ((p : ℚ) / n)) := by
      simp only [NormPoint.phi, hk]; ring
    have herr : np.err H ((p : ℚ) / n) = |np.c| * (qT np.N ((p : ℚ) / n) : ℚ) := by
      simp [NormPoint.err, hk, pos_endpoint H hk]
    refine ⟨?_, fun h => by simp [hk] at h⟩
    rw [hv, hphi, herr, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith

lemma abs_list_sum_sub_le (L : List NormPoint) (f g e : NormPoint → ℚ)
    (h : ∀ a ∈ L, |f a - g a| ≤ e a) :
    |(L.map f).sum - (L.map g).sum| ≤ (L.map e).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    have e1 : f a + (L.map f).sum - (g a + (L.map g).sum) =
        (f a - g a) + ((L.map f).sum - (L.map g).sum) := by ring
    rw [e1]
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

/-- **N3 (the form in `x`).**  For `x = p/n` and every normaliser point `pos · n < p²` (all higher
Legendre terms vanish, e.g. `p² > L n` with `pos ≤ L`), the exact valuation is the closed form
`n φ_norm(x)` up to `normErr(x) = Σ |c| ⌊pos/x⌋` over the sum points (zero for `fact` points). -/
theorem normVal_close {p : ℕ} [Fact p.Prime] (P : PointForm) {n : ℕ} (hn : 0 < n)
    (hwf : ∀ np ∈ P.norm, np.WF P.H n) (hr : ∀ np ∈ P.norm, np.pos P.H * n < (p : ℚ) ^ 2) :
    |P.normVal n p - n * P.phiNorm ((p : ℚ) / n)| ≤ P.normErr ((p : ℚ) / n) := by
  unfold PointForm.normVal PointForm.phiNorm PointForm.normErr
  rw [← List.sum_map_mul_left]
  exact abs_list_sum_sub_le P.norm _ _ _ fun np hnp => (val_close P.H hn (hwf np hnp) (hr np hnp)).1

/-- N3 with the range in the form of C04: every position is `≤ L` and `L n < p²`
(`p ∉ smallPrimes L n`). -/
theorem normVal_close_of_large {p : ℕ} [Fact p.Prime] (P : PointForm) {n : ℕ} (hn : 0 < n)
    (hwf : ∀ np ∈ P.norm, np.WF P.H n) {L : ℚ} (hL : ∀ np ∈ P.norm, np.pos P.H ≤ L)
    (hp : L * n < (p : ℚ) ^ 2) :
    |P.normVal n p - n * P.phiNorm ((p : ℚ) / n)| ≤ P.normErr ((p : ℚ) / n) :=
  normVal_close P hn hwf fun np hnp =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hL np hnp) (Nat.cast_nonneg n)) hp

/-- With only `fact` points the closed form is exact: `v_p(N(n)) = n φ_norm(p/n)`. -/
theorem normVal_eq_of_fact {p : ℕ} [Fact p.Prime] (P : PointForm) {n : ℕ} (hn : 0 < n)
    (hfact : ∀ np ∈ P.norm, np.kind = .fact) (hwf : ∀ np ∈ P.norm, np.WF P.H n)
    (hr : ∀ np ∈ P.norm, np.pos P.H * n < (p : ℚ) ^ 2) :
    P.normVal n p = n * P.phiNorm ((p : ℚ) / n) := by
  unfold PointForm.normVal PointForm.phiNorm
  rw [← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun np hnp =>
    (val_close P.H hn (hwf np hnp) (hr np hnp)).2 (hfact np hnp)

lemma err_le {H x : ℚ} (hx : 0 < x) {np : NormPoint} (hpos : 0 ≤ np.pos H) :
    np.err H x ≤ |np.c| * (np.pos H / x) := by
  have hq : (qT (np.pos H) x : ℚ) ≤ np.pos H / x := Int.floor_le _
  have hq0 : 0 ≤ np.pos H / x := div_nonneg hpos hx.le
  unfold NormPoint.err
  split
  · exact mul_nonneg (abs_nonneg _) hq0
  · exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)

/-- The error is `O(1/x)`: `normErr(x) ≤ (Σ |c| pos) / x`. -/
theorem normErr_le (P : PointForm) {x : ℚ} (hx : 0 < x) (hpos : ∀ np ∈ P.norm, 0 ≤ np.pos P.H) :
    P.normErr x ≤ (P.norm.map fun np => |np.c| * np.pos P.H).sum / x := by
  unfold PointForm.normErr
  have e : (P.norm.map fun np => |np.c| * np.pos P.H).sum / x =
      (P.norm.map fun np => x⁻¹ * (|np.c| * np.pos P.H)).sum := by
    rw [List.sum_map_mul_left, div_eq_mul_inv]
    exact mul_comm _ _
  rw [e]
  refine List.sum_le_sum ?_
  intro np hnp
  have := err_le (H := P.H) hx (hpos np hnp)
  calc np.err P.H x ≤ |np.c| * (np.pos P.H / x) := this
    _ = x⁻¹ * (|np.c| * np.pos P.H) := by rw [div_eq_mul_inv]; ring

/-! ### N4: piecewise-affine form between the breakpoints -/

/-- The breakpoints of `φ_norm`: `x = D/m` for a position `D` (`norm_DS`) and an integer `m ≥ 1`. -/
def PointForm.normBreaks (P : PointForm) : Set ℚ :=
  {x | 0 < x ∧ ∃ np ∈ P.norm, ∃ m : ℕ, 0 < m ∧ x * m = np.pos P.H}

lemma mem_normBreaks_def (P : PointForm) (x : ℚ) :
    x ∈ P.normBreaks ↔ 0 < x ∧ ∃ np ∈ P.norm, ∃ m : ℕ, 0 < m ∧ x * m = np.pos P.H := Iff.rfl

/-- `⌊D/x⌋` is constant on an `x`-interval free of the breakpoints `D/m`. -/
theorem qT_eq_of_no_normBreaks {x₁ x₂ D : ℚ} (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂) (hD : 0 ≤ D)
    (hnb : ∀ x, x₁ ≤ x → x ≤ x₂ → ∀ m : ℕ, 0 < m → x * m ≠ D) : qT D x₁ = qT D x₂ := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ h12
  have hanti : D / x₂ ≤ D / x₁ := div_le_div_of_nonneg_left hD hx₁ h12
  have hle : qT D x₂ ≤ qT D x₁ := Int.floor_mono hanti
  by_contra hne
  have hlt : qT D x₂ < qT D x₁ := lt_of_le_of_ne hle (Ne.symm hne)
  have hq2 : 0 ≤ qT D x₂ := Int.floor_nonneg.mpr (div_nonneg hD hx₂.le)
  have hq1 : 0 < qT D x₁ := lt_of_le_of_lt hq2 hlt
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hq1.le
  have hmpos : 0 < m := by omega
  have hmq : ((m : ℕ) : ℚ) = (qT D x₁ : ℚ) := by rw [hm]; simp
  have hmq0 : (0 : ℚ) < m := by exact_mod_cast hmpos
  -- q₁ x₁ ≤ D < q₁ x₂
  have h1 : (qT D x₁ : ℚ) ≤ D / x₁ := Int.floor_le _
  have h2 : D / x₂ < (qT D x₂ : ℚ) + 1 := Int.lt_floor_add_one _
  have h3 : (qT D x₂ : ℚ) + 1 ≤ (qT D x₁ : ℚ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  rw [le_div_iff₀ hx₁] at h1
  have h4 : D / x₂ < (qT D x₁ : ℚ) := lt_of_lt_of_le h2 h3
  rw [div_lt_iff₀ hx₂] at h4
  rw [← hmq] at h1 h4
  refine hnb (D / m) ?_ ?_ m hmpos (by field_simp)
  · rw [le_div_iff₀ hmq0]; linarith
  · rw [div_le_iff₀ hmq0]; linarith

namespace NormPoint

/-- The constant part of `φ` on the cell of `x₀` (the integer `⌊pos/x₀⌋` frozen). -/
def affA (H x₀ : ℚ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .fact => np.c * (qT np.N x₀ : ℚ)
  | .basis => np.c / np.N * ((qT (np.N * H) x₀ : ℚ) * (np.N * H))
  | .basisEndpoint => np.c / 2 * ((qT np.N x₀ : ℚ) * np.N)

/-- The slope of `φ` on the cell of `x₀`. -/
def affB (H x₀ : ℚ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .fact => 0
  | .basis => -(np.c / np.N * ((qT (np.N * H) x₀ : ℚ) * ((qT (np.N * H) x₀ : ℚ) + 1) / 2))
  | .basisEndpoint => -(np.c / 2 * ((qT np.N x₀ : ℚ) * ((qT np.N x₀ : ℚ) + 1) / 2))

/-- On the cell of `x₀` the value of a point is affine in `x`. -/
lemma phi_eq_aff (H : ℚ) {x x₀ : ℚ} (np : NormPoint) (hq : qT (np.pos H) x = qT (np.pos H) x₀) :
    np.phi H x = np.affA H x₀ + np.affB H x₀ * x := by
  cases hk : np.kind with
  | fact =>
    rw [pos_fact H hk] at hq
    simp only [NormPoint.phi, NormPoint.affA, NormPoint.affB, hk, hq]; ring
  | basis =>
    rw [pos_basis H hk] at hq
    simp only [NormPoint.phi, NormPoint.affA, NormPoint.affB, hk, Fint, hq]; ring
  | basisEndpoint =>
    rw [pos_endpoint H hk] at hq
    simp only [NormPoint.phi, NormPoint.affA, NormPoint.affB, hk, Fint, hq]; ring

end NormPoint

/-- The affine form `A + B x` of `φ_norm` on the cell of `x₀`, as in `norm_affine` of the reader. -/
def PointForm.normAff (P : PointForm) (x₀ : ℚ) : Form :=
  ⟨(P.norm.map fun np => np.affA P.H x₀).sum, (P.norm.map fun np => np.affB P.H x₀).sum⟩

lemma list_sum_aff (L : List NormPoint) (f g : NormPoint → ℚ) (x : ℚ) :
    (L.map fun np => f np + g np * x).sum = (L.map f).sum + (L.map g).sum * x := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

/-- `φ_norm(x) = A + B x` while every `⌊pos/x⌋` is that of `x₀`. -/
theorem phiNorm_eq_aff (P : PointForm) {x x₀ : ℚ}
    (hq : ∀ np ∈ P.norm, qT (np.pos P.H) x = qT (np.pos P.H) x₀) :
    P.phiNorm x = (P.normAff x₀).eval x := by
  simp only [PointForm.phiNorm, PointForm.normAff, Form.eval]
  rw [← list_sum_aff]
  congr 1
  exact List.map_congr_left fun np hnp => NormPoint.phi_eq_aff P.H np (hq np hnp)

/-- **N4.** On an `x`-interval `[x₁, x₂]` free of the breakpoints `normBreaks` (and with all positions
`≥ 0`), `φ_norm(x) = A + B x` with `(A, B) = normAff x₁`: it is piecewise affine, the breakpoints
being `D/m`. -/
theorem phiNorm_affine_on_cell (P : PointForm) {x₁ x₂ : ℚ} (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂)
    (hpos : ∀ np ∈ P.norm, 0 ≤ np.pos P.H)
    (hnb : ∀ x, x₁ ≤ x → x ≤ x₂ → x ∉ P.normBreaks) {x : ℚ} (h1 : x₁ ≤ x) (h2 : x ≤ x₂) :
    P.phiNorm x = (P.normAff x₁).eval x := by
  refine phiNorm_eq_aff P fun np hnp => ?_
  symm
  refine qT_eq_of_no_normBreaks hx₁ h1 (hpos np hnp) fun y hy1 hy2 m hm hyD => ?_
  exact hnb y hy1 (le_trans hy2 h2)
    ((mem_normBreaks_def P y).mpr ⟨lt_of_lt_of_le hx₁ hy1, np, hnp, m, hm, hyD⟩)

/-! ### N5: the breakpoints among the structural breakpoints of `Classes` -/

/-- A normaliser breakpoint is a crossing of the form `⟨D, −m⟩` (`D − m x`, the `φ_T` shape of
`Classes`) with the zero form. -/
lemma mem_normBreaks_iff (P : PointForm) (x : ℚ) :
    x ∈ P.normBreaks ↔ 0 < x ∧ ∃ np ∈ P.norm, ∃ m : ℕ, 0 < m ∧
      (⟨np.pos P.H, -((m : ℤ) : ℚ)⟩ : Form).eval x = (⟨0, 0⟩ : Form).eval x := by
  rw [mem_normBreaks_def]
  simp only [Form.eval]
  constructor
  · rintro ⟨hx, np, hnp, m, hm, h⟩
    refine ⟨hx, np, hnp, m, hm, ?_⟩
    push_cast
    linarith
  · rintro ⟨hx, np, hnp, m, hm, h⟩
    refine ⟨hx, np, hnp, m, hm, ?_⟩
    push_cast at h
    linarith

/-- When the normaliser positions are among the thresholds of a node family, the normaliser
breakpoints are among its structural breakpoints, so the cells of `Classes` (free of `breaks`) are
also free of `normBreaks`. -/
theorem normBreaks_subset_breaks (P : PointForm) (F : NodeFamily)
    (hT : ∀ np ∈ P.norm, 0 < np.pos P.H → np.pos P.H ∈ F.thresholdSet) :
    P.normBreaks ⊆ F.breaks := by
  intro x hxb
  obtain ⟨hx, np, hnp, m, hm, h⟩ := (mem_normBreaks_def P x).mp hxb
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hD : 0 < np.pos P.H := by rw [← h]; exact mul_pos hx hmq
  refine ⟨hx, ⟨np.pos P.H, -((m : ℤ) : ℚ)⟩, ?_, ⟨0, 0⟩, Or.inl rfl, ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨np.pos P.H, hT np hnp hD, (m : ℤ), Or.inl rfl⟩)))
  · intro he
    have := congrArg Form.u he
    simp at this
    exact absurd this hD.ne'
  · simp only [Form.eval]
    push_cast
    linarith

end CatalanCore.Uniform.Content.Generic.UR
