module

public import CatalanCore.Uniform.Content.Generic.UR.InfForm
public import CatalanCore.Uniform.Content.Generic.UR.Decomp
public import CatalanCore.Uniform.Content.Generic.UR.Rungs
public import CatalanCore.Uniform.Content.Generic.UR.MinorRel

@[expose] public section

/-!
# Local case L9 (ledger C37): the point `∞`, the rung theorem for every kind of `ℒ_∞`

The Gram matrix of `ℒ_∞ = Λ_c ∘ Poly` on the sector basis (`X^i`, or `(X²)^i`) has entries `Λ_c(Poly(X^m))`,
`m ≤ 4h`.  `Poly(X^m) = (X^m · num) /ₘ den` has `p`-integral coefficients (`num`, `den` are products of
`X − b`, `b ∈ ℤ`, `den` monic; `intPoly_poly`), and `Λ_c` is, for each kind, `P ↦ s · Σ_d P_d μ_d` on an
integral polynomial of degree `≤ D = 4h + deg num` with the scalar `s` and the moments `μ` of the kind
(`kernelOf`: twisted `z^{k₀}`, `𝒜_d(z)/(1−z)^{d+1}`; moments `μ`; `bernoulliTau` `B`).  Hence every entry has
valuation `≥ infBound = v(s) + min_{d ≤ D} v(μ_d)` (`entry_val_ge`), and the rung list is `h` rungs at
`e = infBound` (`rungRel_infGram`): an unconditional lower bound for every kind, every family and every
character, with no hypothesis on `z`, `μ` or `B`.  At an ordinary prime of a twisted kind (`v z = 0`,
`v(1 − z) = 0`) `e ≥ 0` (`eulerMom_nonneg`); for the umbral moments `e = −1 − v(J!)` (von Staudt).
`InfEntry` rows are assembled in `UR/Readoff` (the table cannot be imported here).
-/

namespace CatalanCore.Uniform.Content.Generic.UR
namespace L9

open Polynomial Finset

variable {K : Type*} [Field K]

/-! ### The valuation ring and integral polynomials -/

/-- The valuation ring `{x | 0 ≤ v x}`. -/
def Rv (v : AddValuation K (WithTop ℤ)) : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' := fun {a b} ha hb => by
    show 0 ≤ v (a * b)
    rw [AddValuation.map_mul]; exact add_nonneg ha hb
  one_mem' := by show 0 ≤ v (1 : K); rw [AddValuation.map_one]
  add_mem' := fun {a b} ha hb => by
    show 0 ≤ v (a + b)
    exact le_trans (le_min ha hb) (AddValuation.map_add v a b)
  zero_mem' := by show 0 ≤ v (0 : K); rw [AddValuation.map_zero]; exact le_top
  neg_mem' := fun {a} ha => by
    show 0 ≤ v (-a)
    rw [AddValuation.map_neg]; exact ha

/-- A polynomial with coefficients in the valuation ring. -/
def IntPoly (v : AddValuation K (WithTop ℤ)) (P : K[X]) : Prop :=
  ∃ q : (Rv v)[X], q.map (Rv v).subtype = P

variable {v : AddValuation K (WithTop ℤ)}

lemma IntPoly.coeff {P : K[X]} (h : IntPoly v P) (d : ℕ) : 0 ≤ v (P.coeff d) := by
  obtain ⟨q, rfl⟩ := h
  rw [coeff_map]
  exact (q.coeff d).2

lemma intPoly_X_pow (m : ℕ) : IntPoly v ((X : K[X]) ^ m) := ⟨X ^ m, by simp⟩

lemma intPoly_mul {P Q : K[X]} (hP : IntPoly v P) (hQ : IntPoly v Q) : IntPoly v (P * Q) := by
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  exact ⟨p * q, by simp⟩

lemma intPoly_derivative {P : K[X]} (hP : IntPoly v P) : IntPoly v (derivative P) := by
  obtain ⟨p, rfl⟩ := hP
  exact ⟨derivative p, by rw [derivative_map]⟩

lemma intPoly_iterate_derivative (J : ℕ) {P : K[X]} (hP : IntPoly v P) :
    IntPoly v (derivative^[J] P) := by
  induction J with
  | zero => exact hP
  | succ J ih =>
    rw [Function.iterate_succ_apply']
    exact intPoly_derivative ih

lemma intPoly_taylor (r : K) (hr : 0 ≤ v r) {P : K[X]} (hP : IntPoly v P) : IntPoly v (taylor r P) := by
  obtain ⟨p, rfl⟩ := hP
  refine ⟨p.comp (X + C ⟨r, hr⟩), ?_⟩
  rw [Polynomial.map_comp, taylor_apply]
  simp

/-- Integers have nonnegative valuation. -/
lemma v_int_nonneg {p : ℕ} (hpv : PAdicVal v p) (z : ℤ) : 0 ≤ v (z : K) := by
  by_cases hz : z = 0
  · simp [hz]
  · have h0 : 0 < z.natAbs := Int.natAbs_pos.2 hz
    have h1 := hpv.nat z.natAbs h0
    rcases Int.natAbs_eq z with h | h
    · have e : (z : K) = (z.natAbs : K) := by
        have := congrArg (fun w : ℤ => (w : K)) h
        simpa using this
      rw [e, h1]; exact_mod_cast Nat.zero_le _
    · have e : (z : K) = -(z.natAbs : K) := by
        have := congrArg (fun w : ℤ => (w : K)) h
        simpa using this
      rw [e, AddValuation.map_neg, h1]; exact_mod_cast Nat.zero_le _

/-- `num` and `den` of a configuration are images of polynomials over the valuation ring, `den` monic. -/
lemma conf_int {p : ℕ} (hpv : PAdicVal v p) (conf : Conf) :
    ∃ qn qd : (Rv v)[X], qd.Monic ∧ qn.map (Rv v).subtype = Conf.num (K := K) conf ∧
      qd.map (Rv v).subtype = Conf.den (K := K) conf := by
  refine ⟨∏ b ∈ conf.pts, (X - C (⟨(b : K), v_int_nonneg hpv b⟩ : Rv v)) ^ (conf.ord b).toNat,
    ∏ b ∈ conf.pts, (X - C (⟨(b : K), v_int_nonneg hpv b⟩ : Rv v)) ^ (-(conf.ord b)).toNat,
    monic_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _, ?_, ?_⟩
  · simp [Conf.num, Polynomial.map_prod]
  · simp [Conf.den, Polynomial.map_prod]

/-- **`Poly(g R)` of an integral `g` is integral.** -/
lemma intPoly_poly {p : ℕ} (hpv : PAdicVal v p) (conf : Conf) {g : K[X]} (hg : IntPoly v g) :
    IntPoly v (conf.poly g) := by
  obtain ⟨qn, qd, hmon, hn, hd⟩ := conf_int hpv conf
  obtain ⟨qg, rfl⟩ := hg
  refine ⟨(qg * qn) /ₘ qd, ?_⟩
  rw [Conf.poly_apply, Polynomial.map_divByMonic _ hmon, Polynomial.map_mul, hn, hd]

lemma natDegree_poly_le (conf : Conf) (g : K[X]) :
    (conf.poly g).natDegree ≤ g.natDegree + (Conf.num (K := K) conf).natDegree := by
  rw [Conf.poly_apply, natDegree_divByMonic _ conf.den_monic]
  have := natDegree_mul_le (p := g) (q := Conf.num (K := K) conf)
  omega

/-! ### The kernel of each kind and the entry bound -/

/-- The scalar and the moment sequence of a kind: `functional P = s · Σ_d (T P)_d μ_d`, `T P` an integral
polynomial of degree `≤ deg P`. -/
def kernelOf : InfKind K → ℤ → K × (ℕ → K)
  | .decaying, _ => (1, fun _ => 0)
  | .twisted z, k₀ => (z ^ k₀, eulerMom z)
  | .moments μ, _ => (1, μ)
  | .bernoulliTau B, _ => (1, B)

/-- The lower bound for the valuation of an entry of degree `≤ D`: `v(s) + min_{d ≤ D} v(μ_d)`. -/
def infBound (v : AddValuation K (WithTop ℤ)) (kind : InfKind K) (k₀ : ℤ) (D : ℕ) : WithTop ℤ :=
  v (kernelOf kind k₀).1 + (range (D + 1)).inf (fun d => v ((kernelOf kind k₀).2 d))

lemma lc_val_ge (μ : ℕ → K) {Q : K[X]} (hQ : IntPoly v Q) {D : ℕ} (hD : Q.natDegree ≤ D) :
    (range (D + 1)).inf (fun d => v (μ d)) ≤ v (Lc μ Q) := by
  rw [Lc_apply]
  refine AddValuation.map_le_sum (v := v) fun d hd => ?_
  have hd' : d < D + 1 := by have := mem_range.1 hd; omega
  rw [AddValuation.map_mul]
  calc (range (D + 1)).inf (fun d => v (μ d)) ≤ v (μ d) := Finset.inf_le (mem_range.2 hd')
    _ ≤ v (Q.coeff d) + v (μ d) := le_add_of_nonneg_left (hQ.coeff d)

lemma natDegree_iterate_le (J : ℕ) (P : K[X]) : (derivative^[J] P).natDegree ≤ P.natDegree :=
  le_trans (natDegree_iterate_derivative P J) (Nat.sub_le _ _)

/-- **The valuation of `Λ_c(P)`** for an integral `P` of degree `≤ D`, every kind. -/
theorem functional_val_ge (kind : InfKind K) (J : ℕ) (k₀ : ℤ) {P : K[X]} (hP : IntPoly v P) {D : ℕ}
    (hD : P.natDegree ≤ D) (hpv : ∃ p, PAdicVal v p) :
    infBound v kind k₀ D ≤ v (kind.functional J k₀ P) := by
  cases kind with
  | decaying => simp [InfKind.functional]
  | twisted z =>
    obtain ⟨p, hpv⟩ := hpv
    simp only [InfKind.functional, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [derivative_pow_apply, AddValuation.map_mul]
    simp only [infBound, kernelOf]
    refine add_le_add le_rfl (lc_val_ge (v := v) (eulerMom z) ?_ ?_)
    · exact intPoly_taylor _ (by simpa using v_int_nonneg hpv k₀) (intPoly_iterate_derivative J hP)
    · rw [natDegree_taylor]; exact le_trans (natDegree_iterate_le J P) hD
  | moments μ =>
    simp only [InfKind.functional, infBound, kernelOf, AddValuation.map_one, zero_add]
    exact lc_val_ge μ hP hD
  | bernoulliTau B =>
    simp only [InfKind.functional, LinearMap.comp_apply, infBound, kernelOf, AddValuation.map_one, zero_add]
    rw [derivative_pow_apply]
    exact lc_val_ge B (intPoly_iterate_derivative _ hP) (le_trans (natDegree_iterate_le _ P) hD)

/-! ### The Gram matrix on the sector basis -/

/-- The Gram matrix on the test basis of the sector (`X^i`, or `(X²)^i` if reflected): the definition of
`secGram` (`UR/Readoff`). -/
noncomputable def gramSec (refl : Bool) (h : ℕ) : PolyForm K →+ Matrix (Fin h) (Fin h) K :=
  if refl = true then
    gramPAdd (fun r : Fin h => ((Polynomial.X : Polynomial K) ^ 2) ^ (r : ℕ))
      (fun s : Fin h => ((Polynomial.X : Polynomial K) ^ 2) ^ (s : ℕ))
  else
    gramPAdd (fun r : Fin h => (Polynomial.X : Polynomial K) ^ (r : ℕ))
      (fun s : Fin h => (Polynomial.X : Polynomial K) ^ (s : ℕ))

lemma gramSec_apply (refl : Bool) (h : ℕ) (L : PolyForm K) (i j : Fin h) :
    ∃ m, m ≤ 4 * h ∧ gramSec refl h L i j = L ((X : K[X]) ^ m) := by
  have hi := i.2
  have hj := j.2
  cases refl
  · refine ⟨(i : ℕ) + (j : ℕ), by omega, ?_⟩
    simp [gramSec, gramPAdd, gram, pow_add]
  · refine ⟨2 * ((i : ℕ) + (j : ℕ)), by omega, ?_⟩
    simp only [gramSec, ite_true, gramPAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gram, Matrix.of_apply]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring

/-- The degree budget: `4h + deg num`. -/
noncomputable def infDeg (conf : Conf) (h : ℕ) : ℕ := 4 * h + (Conf.num (K := K) conf).natDegree

/-- **Every entry of the Gram matrix of `ℒ_∞` has valuation `≥ infBound`.** -/
theorem entry_val_ge {p : ℕ} (hpv : PAdicVal v p) (kind : InfKind K) (J : ℕ) (k₀ : ℤ) (conf : Conf)
    (refl : Bool) (h : ℕ) (i j : Fin h) :
    infBound v kind k₀ (infDeg (K := K) conf h) ≤
      v (gramSec refl h (infForm kind J k₀ conf) i j) := by
  obtain ⟨m, hm, he⟩ := gramSec_apply refl h (infForm kind J k₀ conf) i j
  rw [he]
  unfold infForm
  simp only [LinearMap.comp_apply]
  refine functional_val_ge kind J k₀ (intPoly_poly hpv conf (intPoly_X_pow m)) ?_ ⟨p, hpv⟩
  refine le_trans (natDegree_poly_le conf _) ?_
  unfold infDeg
  rw [natDegree_X_pow]
  omega

/-- The rung `e` of `ℒ_∞`: the bound, as an integer (`0` if it is `⊤`, when the matrix vanishes). -/
noncomputable def infRung (v : AddValuation K (WithTop ℤ)) (kind : InfKind K) (J : ℕ) (k₀ : ℤ) (conf : Conf)
    (h : ℕ) : ℤ := (infBound v kind k₀ (infDeg (K := K) conf h)).untopD 0

lemma coe_infRung_le (kind : InfKind K) (J : ℕ) (k₀ : ℤ) (conf : Conf) (h : ℕ) :
    ((infRung v kind J k₀ conf h : ℤ) : WithTop ℤ) ≤ infBound v kind k₀ (infDeg (K := K) conf h) := by
  unfold infRung
  generalize infBound v kind k₀ (infDeg (K := K) conf h) = b
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe c => simp

/-- `h` rungs at `e`: the rung relation from entrywise bounds. -/
theorem rungRel_replicate {h : ℕ} (e : ℤ) (H : Matrix (Fin h) (Fin h) K)
    (hm : ∀ r c : Fin h, ((e : ℤ) : WithTop ℤ) ≤ v (H r c)) : RungRel v (List.replicate h e) H := by
  have hz : ∀ j, h < j → ∀ f g : Fin j → Fin h, (H.submatrix f g).det = 0 := by
    intro j hj f g
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hj)
    refine Matrix.det_zero_of_row_eq hab ?_
    ext k
    simp [hfab]
  have key := MinorRel.of_entries (v := v) (m := h) e (fun _ => 0) (fun _ => 0) monotone_const
    monotone_const H (by simpa using hm) hz
  exact MinorRel.of_equiv (finCongr (by simp : h = (List.replicate h e).length)) (fun i => by
    simp) key

/-- **The row theorem of the point `∞`, every kind.**  The Gram matrix of `ℒ_∞` has the rung relation with
`h` rungs at `infRung`. -/
theorem rungRel_infGram {p : ℕ} (hpv : PAdicVal v p) (kind : InfKind K) (J : ℕ) (k₀ : ℤ) (conf : Conf)
    (refl : Bool) (h : ℕ) :
    RungRel v (List.replicate h (infRung v kind J k₀ conf h))
      (gramSec refl h (infForm kind J k₀ conf)) :=
  rungRel_replicate _ _ fun i j =>
    le_trans (coe_infRung_le kind J k₀ conf h) (entry_val_ge hpv kind J k₀ conf refl h i j)

/-! ### The sharp polar structure: only the last `r` rows can have valuation `-1` -/

/-- **Structural lemma of the polar row.**  If the rows `i < h - r` of `H` are `p`-integral and every entry has
valuation `≥ -1`, then `H` has the rung relation with `r` rungs at `-1` and `h - r` at `0`
(the list `(−1)^r ++ 0^(h−r)` of [PC] P2(∞)).  Proof: the weights `−1` on the last `r` rows, reversed to be
monotone, in `MinorRel.of_entries`. -/
theorem rungRel_lastRows {h : ℕ} (r : ℕ) (hr : r ≤ h) (H : Matrix (Fin h) (Fin h) K)
    (hint : ∀ i c : Fin h, (i : ℕ) < h - r → 0 ≤ v (H i c))
    (hsing : ∀ i c : Fin h, -1 ≤ v (H i c)) :
    RungRel v (List.replicate r (-1 : ℤ) ++ List.replicate (h - r) 0) H := by
  set H' : Matrix (Fin h) (Fin h) K := H.submatrix Fin.rev id with hH'
  have hz : ∀ j, h < j → ∀ f g : Fin j → Fin h, (H'.submatrix f g).det = 0 := by
    intro j hj f g
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hj)
    refine Matrix.det_zero_of_row_eq hab ?_
    ext k
    simp [hfab]
  have hm : ∀ i c : Fin h, ((0 + (fun i : ℕ => if i < r then (-1 : ℤ) else 0) i + (fun _ : ℕ => (0 : ℤ)) c : ℤ) :
      WithTop ℤ) ≤ v (H' i c) := by
    intro i c
    simp only [hH', Matrix.submatrix_apply, id]
    by_cases hi : (i : ℕ) < r
    · simp only [hi, if_true, zero_add, add_zero]
      exact hsing _ _
    · simp only [hi, if_false, zero_add, add_zero, Int.cast_zero]
      refine hint _ _ ?_
      simp [Fin.val_rev]
      omega
  have mono : Monotone (fun i : ℕ => if i < r then (-1 : ℤ) else 0) := by
    intro a b hab
    simp only
    split_ifs <;> omega
  have key := MinorRel.of_entries (v := v) (m := h) 0 _ (fun _ => 0) mono monotone_const H' hm hz
  have key' : MinorRel v (fun i : Fin h => 0 + (if (i : ℕ) < r then (-1 : ℤ) else 0) + 0) H := by
    intro j f g
    have e : H.submatrix f g = H'.submatrix (Fin.rev ∘ f) g := by
      ext a b; simp [hH']
    rw [e]
    exact key j _ g
  refine MinorRel.of_equiv (finCongr (by simp; omega : h = (List.replicate r (-1 : ℤ) ++
      List.replicate (h - r) 0).length)) ?_ key'
  intro i
  show (List.replicate r (-1 : ℤ) ++ List.replicate (h - r) 0).get (finCongr _ i) = _
  by_cases hi : (i : ℕ) < r
  · simp [hi, List.getElem_append_left, List.length_replicate]
  · rw [List.get_eq_getElem]
    simp only [finCongr_apply, Fin.val_cast]
    rw [List.getElem_append_right (by simp; omega)]
    simp [hi]

/-! ### Ordinary primes of the twisted kind: the rung is `≥ 0` -/

lemma v_nat_nonneg {p : ℕ} (hpv : PAdicVal v p) (m : ℕ) : 0 ≤ v (m : K) := by
  simpa using v_int_nonneg hpv (m : ℤ)

/-- **The Eulerian moments are `p`-integral when `v z ≥ 0` and `v(1 − z) = 0`** (`z ≢ 1 mod p`). -/
theorem eulerMom_nonneg {p : ℕ} (hpv : PAdicVal v p) {z : K} (hz : 0 ≤ v z) (h1 : v (1 - z) = 0)
    (d : ℕ) : 0 ≤ v (eulerMom z d) := by
  have hne : z ≠ 1 := by
    intro h
    rw [h, sub_self, AddValuation.map_zero] at h1
    exact absurd h1 (by simp)
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hrec := eulerMom_rec hne d
    have hv : 0 ≤ v ((1 - z) * eulerMom z d) := by
      rw [hrec]
      refine AddValuation.map_le_add (v := v) (g := (0 : WithTop ℤ)) (by split_ifs <;> simp) ?_
      rw [AddValuation.map_mul]
      refine add_nonneg hz ?_
      refine AddValuation.map_le_sum (v := v) fun i hi => ?_
      rw [AddValuation.map_mul]
      exact add_nonneg (v_nat_nonneg hpv _) (ih i (mem_range.1 hi))
    rwa [AddValuation.map_mul, h1, zero_add] at hv

end L9

end CatalanCore.Uniform.Content.Generic.UR
