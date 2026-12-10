module

public import CatalanCore.GNV.Witness.TablesWord

/-!
# Row chains on packed words (shared stage A)

* `chainStep`/`chainAt`/`chainList`: the diagonal recurrence `T(i+1, j+1) = T(i, j) - s_i u_j`
  with first column `c` and first row `r0` (moment table and zeta table).
* `chebStep`/`chebAt`/`chebList`: the reversed Chebyshev recurrence
  `q_{d+2}(m) = 2 q_{d+1}(m+1) - q_d(m)`.

Each is a few bignum operations per row.  Their digitwise meaning is proved here, with carry
bounds as hypotheses; no data appears in this file.
-/

@[expose] public section

namespace CatalanCore.GNV.Witness

/-! ### Diagonal recurrence rows -/

/-- Row `i+1` from row `i`: first digit `cN`, then `W - s * UW` shifted up one digit
(subtraction as `+ (p - s)`), truncated to `n` digits and reduced mod `p`. -/
def chainStep (R p n cN s UW W : ℕ) : ℕ := cN + R * redw R p n (W + (p - s) * UW)

theorem chainStep_dig {R p n cN s UW W : ℕ} (hp : 0 < p) (hpR : p ≤ R)
    (hW : Bnd R (p - 1) W) (hU : Bnd R (p - 1) UW) (hs : s ≤ p)
    (hcarry : (p - 1) + p * (p - 1) < R) (hc : cN < p) :
    dig R (chainStep R p n cN s UW W) 0 = cN ∧
    (∀ j, j < n → dig R (chainStep R p n cN s UW W) (j + 1) =
      (dig R W j + (p - s) * dig R UW j) % p) ∧
    Bnd R (p - 1) (chainStep R p n cN s UW W) := by
  have hR : 0 < R := lt_of_lt_of_le hp hpR
  have hps : (p - s) * (p - 1) < R :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le p s) le_rfl)
      (lt_of_le_of_lt (Nat.le_add_left _ _) hcarry)
  have hm : Bnd R ((p - s) * (p - 1)) ((p - s) * UW) := hU.mul hR hps
  have hsum : (p - 1) + (p - s) * (p - 1) < R :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le p s) le_rfl) _) hcarry
  have hdig : ∀ j, dig R (W + (p - s) * UW) j = dig R W j + (p - s) * dig R UW j := fun j => by
    rw [dig_add hR hW hm hsum, dig_mul hR hU hps]
  have hdd : ∀ j, dig R (chainStep R p n cN s UW W) (j + 1) =
      dig R (redw R p n (W + (p - s) * UW)) j := fun j => by
    unfold chainStep
    rw [dig_succ, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt (lt_of_lt_of_le hc hpR), zero_add]
  have h0 : dig R (chainStep R p n cN s UW W) 0 = cN := by
    unfold chainStep
    rw [dig_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le hc hpR)]
  refine ⟨h0, fun j hj => ?_, fun i => ?_⟩
  · rw [hdd, dig_redw hp hpR, if_pos hj, hdig]
  · cases i with
    | zero => rw [h0]; omega
    | succ j => rw [hdd]; exact bnd_redw hp hpR _ _ j

/-- Row `i` of the chain, from first row word `W0`, first-column digits `cL`, scalars `sL`. -/
def chainAt (R p n UW : ℕ) (cL sL : List ℕ) (W0 : ℕ) : ℕ → ℕ
  | 0 => W0
  | i + 1 => chainStep R p n (cL.getD (i + 1) 0) (sL.getD i 0) UW (chainAt R p n UW cL sL W0 i)

theorem chainAt_bnd {R p n UW W0 : ℕ} {cL sL : List ℕ} (hp : 0 < p) (hpR : p ≤ R)
    (hcarry : (p - 1) + p * (p - 1) < R) (hW0 : Bnd R (p - 1) W0) (hU : Bnd R (p - 1) UW)
    (hc : ∀ i, cL.getD i 0 < p) (hs : ∀ i, sL.getD i 0 ≤ p) (i : ℕ) :
    Bnd R (p - 1) (chainAt R p n UW cL sL W0 i) := by
  induction i with
  | zero => exact hW0
  | succ i ih => exact (chainStep_dig hp hpR ih hU (hs i) hcarry (hc (i + 1))).2.2

/-- The semantic table of the diagonal recurrence. -/
def Tab {p : ℕ} (r0 c s u : ℕ → ZMod p) : ℕ → ℕ → ZMod p
  | 0, j => r0 j
  | i + 1, 0 => c (i + 1)
  | i + 1, j + 1 => Tab r0 c s u i j - s i * u j

theorem chainAt_tab {R p n UW W0 : ℕ} {cL sL : List ℕ} (hp : 0 < p) (hpR : p ≤ R)
    (hcarry : (p - 1) + p * (p - 1) < R) (hW0 : Bnd R (p - 1) W0) (hU : Bnd R (p - 1) UW)
    (hc : ∀ i, cL.getD i 0 < p) (hs : ∀ i, sL.getD i 0 ≤ p)
    (r0 c s u : ℕ → ZMod p)
    (h0 : ∀ j, j ≤ n → (dig R W0 j : ZMod p) = r0 j)
    (hc' : ∀ i, (cL.getD i 0 : ZMod p) = c i) (hs' : ∀ i, (sL.getD i 0 : ZMod p) = s i)
    (hu : ∀ j, j < n → (dig R UW j : ZMod p) = u j) (i : ℕ) :
    ∀ j, j ≤ n → (dig R (chainAt R p n UW cL sL W0 i) j : ZMod p) = Tab r0 c s u i j := by
  induction i with
  | zero => intro j hj; exact h0 j hj
  | succ i ih =>
    intro j hj
    have hb := chainAt_bnd (n := n) (UW := UW) (W0 := W0) (cL := cL) (sL := sL)
      hp hpR hcarry hW0 hU hc hs i
    obtain ⟨d0, d1, _⟩ := chainStep_dig (n := n) hp hpR hb hU (hs i) hcarry (hc (i + 1))
    cases j with
    | zero =>
      show (dig R (chainStep R p n (cL.getD (i + 1) 0) (sL.getD i 0) UW
        (chainAt R p n UW cL sL W0 i)) 0 : ZMod p) = c (i + 1)
      rw [d0, hc']
    | succ j =>
      show (dig R (chainStep R p n (cL.getD (i + 1) 0) (sL.getD i 0) UW
        (chainAt R p n UW cL sL W0 i)) (j + 1) : ZMod p) = Tab r0 c s u i j - s i * u j
      rw [d1 j (by omega), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub (hs i), ZMod.natCast_self, ih j (by omega), hu j (by omega), hs']
      ring

/-- Kernel-strict evaluation of rows `i, i+1, …`; `m` rows, starting from row word `W` at index `i`. -/
def chainList (R p n UW : ℕ) (cL sL : List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m + 1, i, W => forceNat W fun W =>
      W :: chainList R p n UW cL sL m (i + 1)
        (chainStep R p n (cL.getD (i + 1) 0) (sL.getD i 0) UW W)

theorem chainList_getD (R p n UW W0 : ℕ) (cL sL : List ℕ) :
    ∀ m i j, j < m →
      (chainList R p n UW cL sL m i (chainAt R p n UW cL sL W0 i)).getD j 0 =
        chainAt R p n UW cL sL W0 (i + j) := by
  intro m
  induction m with
  | zero => intro i j hj; omega
  | succ m ih =>
    intro i j hj
    simp only [chainList, forceNat_eq]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ]
      have := ih (i + 1) j (by omega)
      have e : chainAt R p n UW cL sL W0 (i + 1) =
          chainStep R p n (cL.getD (i + 1) 0) (sL.getD i 0) UW (chainAt R p n UW cL sL W0 i) := rfl
      rw [← e, this]
      congr 1
      omega

/-! ### Reversed Chebyshev rows -/

/-- `q_{d+2} = 2 (q_{d+1} / X) - q_d`, reduced mod `p`, `n` digits. -/
def chebStep (R p n a b : ℕ) : ℕ := redw R p n (2 * (b / R) + (p - 1) * a)

theorem chebStep_dig {R p n a b : ℕ} (hp : 0 < p) (hpR : p ≤ R)
    (ha : Bnd R (p - 1) a) (hb : Bnd R (p - 1) b) (hcarry : 2 * (p - 1) + (p - 1) * (p - 1) < R) :
    (∀ m, m < n → dig R (chebStep R p n a b) m =
      (2 * dig R b (m + 1) + (p - 1) * dig R a m) % p) ∧
    (∀ m, n ≤ m → dig R (chebStep R p n a b) m = 0) ∧
    Bnd R (p - 1) (chebStep R p n a b) := by
  have hR : 0 < R := lt_of_lt_of_le hp hpR
  have h2 : 2 * (p - 1) < R := lt_of_le_of_lt (Nat.le_add_right _ _) hcarry
  have h3 : (p - 1) * (p - 1) < R := lt_of_le_of_lt (Nat.le_add_left _ _) hcarry
  have hbd : Bnd R (2 * (p - 1)) (2 * (b / R)) := (hb.div).mul hR h2
  have hma : Bnd R ((p - 1) * (p - 1)) ((p - 1) * a) := ha.mul hR h3
  have hdig : ∀ m, dig R (2 * (b / R) + (p - 1) * a) m = 2 * dig R b (m + 1) + (p - 1) * dig R a m :=
    fun m => by
      rw [dig_add hR hbd hma hcarry, dig_mul hR hb.div h2, dig_mul hR ha h3, ← dig_succ]
  refine ⟨fun m hm => ?_, fun m hm => ?_, bnd_redw hp hpR _ _⟩
  · unfold chebStep
    rw [dig_redw hp hpR, if_pos hm, hdig]
  · unfold chebStep
    rw [dig_redw hp hpR, if_neg (by omega)]

/-- Row `d` of the Chebyshev chain from first two rows. -/
def chebAt (R p n Q0 Q1 : ℕ) : ℕ → ℕ
  | 0 => Q0
  | 1 => Q1
  | d + 2 => chebStep R p n (chebAt R p n Q0 Q1 d) (chebAt R p n Q0 Q1 (d + 1))

theorem chebAt_bnd {R p n Q0 Q1 : ℕ} (hp : 0 < p) (hpR : p ≤ R)
    (hcarry : 2 * (p - 1) + (p - 1) * (p - 1) < R) (h0 : Bnd R (p - 1) Q0)
    (h1 : Bnd R (p - 1) Q1) (d : ℕ) :
    Bnd R (p - 1) (chebAt R p n Q0 Q1 d) ∧ Bnd R (p - 1) (chebAt R p n Q0 Q1 (d + 1)) := by
  induction d with
  | zero => exact ⟨h0, h1⟩
  | succ d ih => exact ⟨ih.2, (chebStep_dig hp hpR ih.1 ih.2 hcarry).2.2⟩

/-- Kernel-strict evaluation of consecutive Chebyshev rows. -/
def chebList (R p n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m + 1, a, b => forceNat a fun a => forceNat b fun b =>
      a :: chebList R p n m b (chebStep R p n a b)

theorem chebList_getD (R p n Q0 Q1 : ℕ) :
    ∀ m d j, j < m →
      (chebList R p n m (chebAt R p n Q0 Q1 d) (chebAt R p n Q0 Q1 (d + 1))).getD j 0 =
        chebAt R p n Q0 Q1 (d + j) := by
  intro m
  induction m with
  | zero => intro d j hj; omega
  | succ m ih =>
    intro d j hj
    simp only [chebList, forceNat_eq]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ]
      have := ih (d + 1) j (by omega)
      have e : chebStep R p n (chebAt R p n Q0 Q1 d) (chebAt R p n Q0 Q1 (d + 1)) =
          chebAt R p n Q0 Q1 (d + 1 + 1) := rfl
      rw [e, this]
      congr 1
      omega

end CatalanCore.GNV.Witness
