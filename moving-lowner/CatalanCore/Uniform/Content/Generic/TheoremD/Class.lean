module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Theorem D, layer 1: the p-adic class weights at integer points (row C06)

For a prime `p`, a parameter `c ∈ ℤ_p`, the Dwork residue `d(c) ∈ [0,p)` (`c + d(c) ≡ 0 mod p`) and the
Dwork prime `c'` (`c + d(c) = p c'`), and `n = k₀ + p y` with `k₀ < p`:

`(c)_n = p^y · φ_c(k₀,y) · (c')_y · U(c,n)`,  `φ_c = (p (y + c'))^{[d(c) < k₀]}`,

where `U(c,n) = ∏_{j<n, p ∤ c+j} (c+j)` is a product of `p`-adic units (it is `(-1)^n Γ_p(c+n)/Γ_p(c)`;
Morita's `Γ_p` is not built, the consumers need only `‖U‖ = 1`).  Consequently, for the weight
`w(k) = z^k ∏ (a_j)_k/(b_j)_k` and the level-1 weight `w'(y) = (z^p)^y ∏ (a_j')_y/(b_j')_y`,

`w(k₀ + p y) = w'(y) · W_{k₀}(y)`,  `W_{k₀} = z^{k₀} · ∏φ_a/∏φ_b · ∏U(a,n)/∏U(b,n)`,

with `‖∏U(a)/∏U(b)‖ = 1` (`norm_uRatio`): the unit part has valuation 0 (Theorem D(1), Lemma W(1)).
-/

namespace CatalanCore.Uniform.Content.Generic.TheoremD

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Dwork's prime -/

/-- `d(c) ∈ [0,p)` with `c + d(c) ≡ 0 (mod p)`. -/
noncomputable def dwork (c : ℤ_[p]) : ℕ := (-(PadicInt.toZMod c)).val

lemma dwork_lt (c : ℤ_[p]) : dwork c < p := ZMod.val_lt _

lemma p_dvd_iff (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma dvd_add_nat_iff (c : ℤ_[p]) (n : ℕ) :
    (p : ℤ_[p]) ∣ c + (n : ℤ_[p]) ↔ n % p = dwork c := by
  rw [p_dvd_iff, map_add, map_natCast]
  have hd : ((dwork c : ℕ) : ZMod p) = -(PadicInt.toZMod c) := by
    simp [dwork]
  constructor
  · intro h
    have : (n : ZMod p) = (dwork c : ZMod p) := by
      rw [hd]; linear_combination h
    have h2 := (ZMod.natCast_eq_natCast_iff' n (dwork c) p).1 this
    rwa [Nat.mod_eq_of_lt (dwork_lt c)] at h2
  · intro h
    have : (n : ZMod p) = (dwork c : ZMod p) := by
      apply (ZMod.natCast_eq_natCast_iff' n (dwork c) p).2
      rwa [Nat.mod_eq_of_lt (dwork_lt c)]
    rw [this, hd]; ring

lemma exists_dprime (c : ℤ_[p]) : ∃ c' : ℤ_[p], c + (dwork c : ℤ_[p]) = p * c' := by
  have h := (dvd_add_nat_iff c (dwork c)).2 (Nat.mod_eq_of_lt (dwork_lt c))
  exact h

/-- Dwork's prime `c' = (c + d(c))/p`. -/
noncomputable def dprime (c : ℤ_[p]) : ℤ_[p] := Classical.choose (exists_dprime c)

lemma dprime_spec (c : ℤ_[p]) : c + (dwork c : ℤ_[p]) = p * dprime c :=
  Classical.choose_spec (exists_dprime c)

/-- `c ∈ ℤ_{≤0}`. -/
def NonPos (c : ℤ_[p]) : Prop := ∃ n : ℕ, c = -(n : ℤ_[p])

lemma not_nonpos_dprime {c : ℤ_[p]} (h : ¬ NonPos c) : ¬ NonPos (dprime c) := by
  rintro ⟨n, hn⟩
  apply h
  refine ⟨p * n + dwork c, ?_⟩
  have := dprime_spec c
  rw [hn] at this
  push_cast
  linear_combination this

/-! ### Counting the `p`-divisible factors -/

/-- number of `j < n` with `j ≡ d (mod p)`. -/
def cntd (p d n : ℕ) : ℕ := (n + (p - 1 - d)) / p

lemma cntd_succ_eq {d n : ℕ} (hd : d < p) (h : n % p = d) :
    cntd p d (n + 1) = cntd p d n + 1 ∧ cntd p d n = n / p := by
  have hp0 : 0 < p := hp.out.pos
  have hn : n = p * (n / p) + d := by
    have := Nat.div_add_mod n p; omega
  have key : ∀ t : ℕ, (p - 1 + p * t) / p = t := by
    intro t
    rw [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (by omega)]; simp
  obtain ⟨a, ha⟩ : ∃ a, a = p * (n / p) := ⟨_, rfl⟩
  have h1 : n + (p - 1 - d) = (p - 1) + p * (n / p) := by
    rw [← ha] at hn ⊢; omega
  have h2 : n + 1 + (p - 1 - d) = p * (n / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  unfold cntd
  rw [h1, h2, key, Nat.mul_div_cancel_left _ hp0]
  exact ⟨rfl, rfl⟩

lemma cntd_succ_ne {d n : ℕ} (hd : d < p) (h : n % p ≠ d) :
    cntd p d (n + 1) = cntd p d n := by
  have hp0 : 0 < p := hp.out.pos
  unfold cntd
  have : n + 1 + (p - 1 - d) = (n + (p - 1 - d)) + 1 := by omega
  rw [this, Nat.succ_div]
  have hnd : ¬ p ∣ n + (p - 1 - d) + 1 := by
    rintro ⟨k, hk⟩
    apply h
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    rw [Nat.mul_add] at hk
    have : n = p * q + d := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  simp [hnd]

lemma cntd_class {d k₀ y : ℕ} (hd : d < p) (hk : k₀ < p) :
    cntd p d (k₀ + p * y) = y + if d < k₀ then 1 else 0 := by
  have hp0 : 0 < p := hp.out.pos
  unfold cntd
  have : k₀ + p * y + (p - 1 - d) = (k₀ + (p - 1 - d)) + p * y := by omega
  rw [this, Nat.add_mul_div_left _ _ hp0]
  by_cases h : d < k₀
  · have : (k₀ + (p - 1 - d)) / p = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [this]; simp [h]; omega
  · have : (k₀ + (p - 1 - d)) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; simp [h]

/-! ### The factorisation of a Pochhammer symbol -/

/-- `(c)_n = ∏_{j<n} (c + j)` in `ℤ_p`. -/
noncomputable def poch (c : ℤ_[p]) (n : ℕ) : ℤ_[p] := ∏ j ∈ range n, (c + (j : ℤ_[p]))

/-- the product of the `p`-unit factors `c + j`, `j < n` (`= (-1)^n Γ_p(c+n)/Γ_p(c)`). -/
noncomputable def unitPart (c : ℤ_[p]) (n : ℕ) : ℤ_[p] :=
  ∏ j ∈ (range n).filter (fun j => j % p ≠ dwork c), (c + (j : ℤ_[p]))

lemma poch_succ (c : ℤ_[p]) (n : ℕ) : poch c (n + 1) = poch c n * (c + (n : ℤ_[p])) := by
  simp [poch, prod_range_succ]

lemma unitPart_succ (c : ℤ_[p]) (n : ℕ) :
    unitPart c (n + 1) = unitPart c n * (if n % p = dwork c then 1 else c + (n : ℤ_[p])) := by
  unfold unitPart
  rw [range_add_one, filter_insert]
  by_cases h : n % p = dwork c
  · simp [h]
  · simp [h, mul_comm]

lemma isUnit_unitPart (c : ℤ_[p]) (n : ℕ) : IsUnit (unitPart c n) := by
  unfold unitPart
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
  intro j hj
  rw [mem_filter] at hj
  rw [PadicInt.isUnit_iff]
  have hnd : ¬ (p : ℤ_[p]) ∣ c + (j : ℤ_[p]) := fun h =>
    hj.2 ((dvd_add_nat_iff c j).1 h)
  have : ¬ ‖c + (j : ℤ_[p])‖ < 1 := fun h => hnd ((PadicInt.norm_lt_one_iff_dvd _).1 h)
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 this)

/-- Lemma W(1), local form: `(c)_n = p^(cnt) (c')_(cnt) U(c,n)`. -/
lemma poch_split (c : ℤ_[p]) (n : ℕ) :
    poch c n = (p : ℤ_[p]) ^ cntd p (dwork c) n * poch (dprime c) (cntd p (dwork c) n) *
      unitPart c n := by
  induction n with
  | zero =>
    have h0 : cntd p (dwork c) 0 = 0 := by
      unfold cntd; exact Nat.div_eq_of_lt (by have := dwork_lt c; omega)
    simp [poch, unitPart, h0]
  | succ n ih =>
    have hd := dwork_lt (p := p) c
    rw [poch_succ, ih, unitPart_succ]
    by_cases h : n % p = dwork c
    · obtain ⟨h1, h2⟩ := cntd_succ_eq hd h
      rw [h1, poch_succ, if_pos h]
      have hn : (n : ℤ_[p]) = (dwork c : ℤ_[p]) + p * ((n / p : ℕ) : ℤ_[p]) := by
        have := Nat.div_add_mod n p
        rw [h] at this
        exact_mod_cast (by omega : n = dwork c + p * (n / p))
      have : c + (n : ℤ_[p]) = p * (dprime c + ((cntd p (dwork c) n : ℕ) : ℤ_[p])) := by
        rw [h2, hn]
        have := dprime_spec c
        linear_combination this
      rw [this]; ring
    · rw [cntd_succ_ne hd h, if_neg h]; ring

/-- the same for `n = k₀ + p y`, `k₀ < p`. -/
lemma poch_class (c : ℤ_[p]) {k₀ : ℕ} (hk : k₀ < p) (y : ℕ) :
    poch c (k₀ + p * y) =
      (p : ℤ_[p]) ^ y * ((p : ℤ_[p]) * (dprime c + y)) ^ (if dwork c < k₀ then 1 else 0) *
        poch (dprime c) y * unitPart c (k₀ + p * y) := by
  rw [poch_split, cntd_class (dwork_lt c) hk]
  by_cases h : dwork c < k₀
  · simp only [h, if_true, pow_add, pow_one, poch_succ, mul_pow]
    ring
  · simp [h]

/-! ### Class weights in `ℚ_p` -/

/-- a datum `(z; a; b; i)` with `r` pairs. -/
structure Datum (p : ℕ) [Fact p.Prime] where
  r : ℕ
  z : ℤ_[p]
  a : Fin r → ℤ_[p]
  b : Fin r → ℤ_[p]
  i : ℕ

/-- the hypotheses of Theorem D on a datum: `z ∈ ℤ_p^×`, parameters not in `ℤ_{≤0}`. -/
structure Datum.Good (D : Datum p) : Prop where
  z_unit : IsUnit D.z
  a_ne : ∀ j, ¬ NonPos (D.a j)
  b_ne : ∀ j, ¬ NonPos (D.b j)

/-- the weight `w(k) = z^k ∏ (a_j)_k/(b_j)_k`. -/
noncomputable def Datum.w (D : Datum p) (k : ℕ) : ℚ_[p] :=
  (D.z : ℚ_[p]) ^ k * ∏ j, ((poch (D.a j) k : ℤ_[p]) : ℚ_[p]) / ((poch (D.b j) k : ℤ_[p]) : ℚ_[p])

/-- the level-1 weight `w'(y) = (z^p)^y ∏ (a_j')_y/(b_j')_y` (Dwork-primed parameters). -/
noncomputable def Datum.w1 (D : Datum p) (y : ℕ) : ℚ_[p] :=
  ((D.z : ℚ_[p]) ^ p) ^ y *
    ∏ j, ((poch (dprime (D.a j)) y : ℤ_[p]) : ℚ_[p]) / ((poch (dprime (D.b j)) y : ℤ_[p]) : ℚ_[p])

/-- the flavour factor `φ_c(k₀)(y) = (p (y + c'))^{[d(c) < k₀]}`. -/
noncomputable def flavour (c : ℤ_[p]) (k₀ y : ℕ) : ℚ_[p] :=
  ((p : ℚ_[p]) * ((dprime c : ℚ_[p]) + y)) ^ (if dwork c < k₀ then 1 else 0)

/-- the unit ratio `∏ U(a_j,n)/∏ U(b_j,n)`, `n = k₀ + p y` (`= ∏ Γ_p(a_j+n)Γ_p(b_j)/Γ_p(a_j)Γ_p(b_j+n)`). -/
noncomputable def Datum.uRatio (D : Datum p) (k₀ y : ℕ) : ℚ_[p] :=
  (∏ j, ((unitPart (D.a j) (k₀ + p * y) : ℤ_[p]) : ℚ_[p])) /
    ∏ j, ((unitPart (D.b j) (k₀ + p * y) : ℤ_[p]) : ℚ_[p])

/-- the class weight `W_{k₀}(y) = z^{k₀} ∏φ_a/∏φ_b · uRatio`
(`= z^{k₀} p^{e(k₀)} ϱ_{k₀}(y) 𝔲_{k₀}(y)` of the paper). -/
noncomputable def Datum.W (D : Datum p) (k₀ y : ℕ) : ℚ_[p] :=
  (D.z : ℚ_[p]) ^ k₀ * ((∏ j, flavour (D.a j) k₀ y) / ∏ j, flavour (D.b j) k₀ y) * D.uRatio k₀ y

/-- **Theorem D(1)**, class weights: `w(k₀ + p y) = w'(y) · W_{k₀}(y)` exactly, for all `y`. -/
theorem classWeight_eq (D : Datum p) {k₀ : ℕ} (hk : k₀ < p) (y : ℕ) :
    D.w (k₀ + p * y) = D.w1 y * D.W k₀ y := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpy : (p : ℚ_[p]) ^ y ≠ 0 := pow_ne_zero _ hp0
  have key : ∀ c : ℤ_[p], ((poch c (k₀ + p * y) : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ y * flavour c k₀ y * ((poch (dprime c) y : ℤ_[p]) : ℚ_[p]) *
        ((unitPart c (k₀ + p * y) : ℤ_[p]) : ℚ_[p]) := by
    intro c
    rw [poch_class c hk y]
    push_cast
    simp [flavour]
  unfold Datum.w Datum.w1 Datum.W Datum.uRatio
  simp_rw [key]
  have hz : (D.z : ℚ_[p]) ^ (k₀ + p * y) = (D.z : ℚ_[p]) ^ k₀ * ((D.z : ℚ_[p]) ^ p) ^ y := by
    rw [pow_add, pow_mul]
  rw [hz]
  have : ∀ j : Fin D.r,
      ((p : ℚ_[p]) ^ y * flavour (D.a j) k₀ y * ((poch (dprime (D.a j)) y : ℤ_[p]) : ℚ_[p]) *
          ((unitPart (D.a j) (k₀ + p * y) : ℤ_[p]) : ℚ_[p])) /
        ((p : ℚ_[p]) ^ y * flavour (D.b j) k₀ y * ((poch (dprime (D.b j)) y : ℤ_[p]) : ℚ_[p]) *
          ((unitPart (D.b j) (k₀ + p * y) : ℤ_[p]) : ℚ_[p])) =
      (((poch (dprime (D.a j)) y : ℤ_[p]) : ℚ_[p]) / ((poch (dprime (D.b j)) y : ℤ_[p]) : ℚ_[p])) *
        (flavour (D.a j) k₀ y / flavour (D.b j) k₀ y) *
        (((unitPart (D.a j) (k₀ + p * y) : ℤ_[p]) : ℚ_[p]) /
          ((unitPart (D.b j) (k₀ + p * y) : ℤ_[p]) : ℚ_[p])) := by
    intro j
    rw [mul_div_mul_comm, mul_div_mul_comm, mul_div_mul_left _ _ hpy]
    ring
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_div_distrib, Finset.prod_div_distrib]
  ring

/-- the unit part has valuation 0: `‖uRatio‖ = 1`. -/
theorem norm_uRatio (D : Datum p) (k₀ y : ℕ) : ‖D.uRatio k₀ y‖ = 1 := by
  have h : ∀ c : ℤ_[p], ‖((unitPart c (k₀ + p * y) : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    intro c
    rw [PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.1 (isUnit_unitPart c _)
  unfold Datum.uRatio
  rw [norm_div, norm_prod, norm_prod]
  simp [h]

/-- the norm of the class weight is the norm of the flavour factor (`z` a unit): the valuation of
the class weight is `e(k₀)` plus that of the flavour `ϱ_{k₀}(y)`. -/
theorem norm_W (D : Datum p) (hz : IsUnit D.z) (k₀ y : ℕ) :
    ‖D.W k₀ y‖ = ‖(∏ j, flavour (D.a j) k₀ y) / ∏ j, flavour (D.b j) k₀ y‖ := by
  unfold Datum.W
  have : ‖(D.z : ℚ_[p])‖ = 1 := by
    rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.1 hz
  rw [norm_mul, norm_mul, norm_pow, this, norm_uRatio]; simp

end CatalanCore.Uniform.Content.Generic.TheoremD
