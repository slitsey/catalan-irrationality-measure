module

public import CatalanCore.Uniform.Content.Generic.UR.ClassRank
public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm
public import CatalanCore.Uniform.Content.Generic.UR.Rungs

@[expose] public section

/-!
# The reflected spine (F1 §3, Theorem 3.1 (7)): classes `±ρ` and the ramified class `0`

For a reflected family the test functions are the even polynomials `F(φ(x))`, `φ(x) = x²`: the Gram
matrix is `(ℒ(X^{2(r+s)}))`.  The weight `R` is symmetric, the points lie at both signs `±j`, and the
y-class `ρ` consists of the two x-classes `ρ` and `−ρ` (`ρ ≢ −ρ`), the class `0` is ramified (one x-class
containing both signs).  The local basis is `Q_ρ = φ − ρ²`: at a point `a ≡ ±ρ` one factor of
`a² − ρ² = (a − ρ)(a + ρ)` is divisible by `p`, so `Q_ρ^m` is `Bd m`; at `a ≡ 0`, `x²` is `Bd 2`.

* `reflHankel_minorRel`: for `ρ ≢ −ρ`, with the two x-classes in the bulk regime and equal net orders
  (`R(−x) = ±R(x)`), the Gram matrix of `ℒ_ρ + ℒ_{−ρ}` on `X^{2(r+s)}` has the relation with the rungs
  `N − J + 2i` (the entries add, no pooling: the two x-classes are two terms of one matrix).
* `reflRamified_minorRel`: for the ramified class the rungs are `N₀ − J + 4i` (`N₀` over both signs).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open scoped Matrix

noncomputable section

section Refl

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The germ family of the powers of a polynomial `q`: `Φ_rs = q^{r+s}`. -/
def qFam (q : Polynomial K) (h : ℕ) : Fin h → Fin h → Germs K :=
  fun r s => polyGerms (q ^ ((r : ℕ) + (s : ℕ)))

/-- The germ family of the shifted powers `(q − β)^{r+s}`. -/
def qShiftFam (q : Polynomial K) (β : K) (h : ℕ) : Fin h → Fin h → Germs K :=
  fun r s => polyGerms ((q - Polynomial.C β) ^ ((r : ℕ) + (s : ℕ)))

lemma poly_expand_q (q : Polynomial K) (β : K) {h r : ℕ} (hr : r < h) :
    q ^ r = ∑ k : Fin h, Umat β h ⟨r, hr⟩ k • (q - Polynomial.C β) ^ (k : ℕ) := by
  have h1 : q = (q - Polynomial.C β) + Polynomial.C β := by ring
  have h2 : ∑ k : Fin h, Umat β h ⟨r, hr⟩ k • (q - Polynomial.C β) ^ (k : ℕ) =
      ∑ k ∈ Finset.range h, ((r.choose k : K) * β ^ (r - k)) • (q - Polynomial.C β) ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => ((r.choose k : K) * β ^ (r - k)) •
      (q - Polynomial.C β) ^ k) h
  rw [h2]
  have hsub : Finset.range (r + 1) ⊆ Finset.range h := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · conv_lhs => rw [h1, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.smul_eq_C_mul]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · intro m _ hm
    have : r < m := by simpa using hm
    simp [Nat.choose_eq_zero_of_lt this]

lemma gram_pow_q (L : Germs K →ₗ[K] K) (q : Polynomial K) (β : K) (h : ℕ) :
    gramG L (qFam q h) = Umat β h * gramG L (qShiftFam q β h) * (Umat β h)ᵀ := by
  ext r s
  have key : q ^ ((r : ℕ) + (s : ℕ)) =
      ∑ k : Fin h, ∑ l : Fin h, (Umat β h r k * Umat β h s l) •
        (q - Polynomial.C β) ^ ((k : ℕ) + (l : ℕ)) := by
    rw [pow_add]
    conv_lhs => rw [poly_expand_q q β r.2, poly_expand_q q β s.2]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, ← pow_add]
  simp only [gramG, qFam, qShiftFam, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [key]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma jetGerm_pow (a : K) (P : Polynomial K) (m : ℕ) : jetGerm a (P ^ m) = (jetGerm a P) ^ m := by
  induction m with
  | zero =>
    have h1 : jetGerm a 1 = 1 := by
      ext k
      simp only [jetGerm, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
        Polynomial.taylor_one, Polynomial.coeff_C, PowerSeries.coeff_one]
    rw [pow_zero, pow_zero]
    exact h1
  | succ m ih => rw [pow_succ, jetGerm_mul, ih, pow_succ]

/-- The germ of `x² − β` at a point `a` is `Bd A` when `v (a² − β) ≥ A` and `v (2a) ≥ A − 1`
(`A ≤ 2`). -/
lemma jetGerm_sq_bd {a β : K} {A : ℤ} (hA : A ≤ 2) (h0 : ((A : ℤ) : WithTop ℤ) ≤ v (a ^ 2 - β))
    (h1 : ((A - 1 : ℤ) : WithTop ℤ) ≤ v (2 * a)) :
    Bd v A (jetGerm a (Polynomial.X ^ 2 - Polynomial.C β)) := by
  have htay : Polynomial.taylor a (Polynomial.X ^ 2 - Polynomial.C β) =
      Polynomial.X ^ 2 + Polynomial.C (2 * a) * Polynomial.X + Polynomial.C (a ^ 2 - β) := by
    rw [Polynomial.taylor_apply]
    simp only [Polynomial.sub_comp, Polynomial.X_pow_comp, Polynomial.C_comp, map_sub, map_mul,
      map_pow, map_ofNat]
    ring
  intro k
  show _ ≤ v (PowerSeries.coeff k (PowerSeries.mk fun i =>
    (Polynomial.taylor a (Polynomial.X ^ 2 - Polynomial.C β)).coeff i))
  rw [PowerSeries.coeff_mk, htay]
  have hcf : ∀ i : ℕ, (Polynomial.X ^ 2 + Polynomial.C (2 * a) * Polynomial.X +
      Polynomial.C (a ^ 2 - β)).coeff i =
      (if i = 2 then 1 else 0) + 2 * a * (if 1 = i then 1 else 0) + (if i = 0 then a ^ 2 - β else 0) := by
    intro i
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
  rw [hcf]
  by_cases hk0 : k = 0
  · subst hk0
    simpa using h0
  by_cases hk1 : k = 1
  · subst hk1
    simpa using h1
  by_cases hk2 : k = 2
  · subst hk2
    have hz : (if (2 : ℕ) = 2 then (1 : K) else 0) + 2 * a * (if 1 = 2 then (1 : K) else 0) +
        (if (2 : ℕ) = 0 then a ^ 2 - β else 0) = 1 := by simp
    rw [hz, AddValuation.map_one]
    have : (((A - ((2 : ℕ) : ℤ) : ℤ) : WithTop ℤ)) ≤ ((0 : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by omega)
    simpa using this
  · have hk1' : ¬ (1 = k) := fun h => hk1 h.symm
    have hz : (if k = 2 then (1 : K) else 0) + 2 * a * (if 1 = k then (1 : K) else 0) +
        (if k = 0 then a ^ 2 - β else 0) = 0 := by simp [hk0, hk1', hk2]
    rw [hz, AddValuation.map_zero]
    exact le_top

lemma v_sq_sub_ge {a ρ : ℤ} {p : ℕ} (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K))
    (hdvd : ∀ x y : ℤ, x % (p : ℤ) = y % (p : ℤ) → 1 ≤ v (((x - y : ℤ)) : K))
    (h : a % (p : ℤ) = ρ % (p : ℤ) ∨ a % (p : ℤ) = (-ρ) % (p : ℤ)) :
    ((1 : ℤ) : WithTop ℤ) ≤ v ((a : K) ^ 2 - ((ρ ^ 2 : ℤ) : K)) := by
  have e : (a : K) ^ 2 - ((ρ ^ 2 : ℤ) : K) = ((a - ρ : ℤ) : K) * ((a + ρ : ℤ) : K) := by
    push_cast; ring
  rw [e, AddValuation.map_mul]
  rcases h with h | h
  · exact le_trans (by simpa using hdvd a ρ h) (le_add_of_nonneg_right (hint _))
  · have := hdvd a (-ρ) h
    rw [show a - -ρ = a + ρ by ring] at this
    exact le_trans (by simpa using this) (le_add_of_nonneg_left (hint _))

/-- **The reflected spine, y-class `ρ ≢ −ρ`.** -/
theorem reflHankel_minorRel {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hB' : Bulk v conf p (-ρ)) (hsym : conf.netC p ρ = conf.netC p (-ρ))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) (h : ℕ) :
    MinorRel v (fun i : Fin h => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
        (qFam (Polynomial.X ^ 2) h)) := by
  set β : K := ((ρ ^ 2 : ℤ) : K) with hβ
  have hbd : ∀ (r s : Fin h) (a : ℤ), (a % (p : ℤ) = ρ % (p : ℤ) ∨ a % (p : ℤ) = (-ρ) % (p : ℤ)) →
      Bd v (((r : ℕ) + (s : ℕ) : ℕ) : ℤ) (qShiftFam (Polynomial.X ^ 2) β h r s a) := by
    intro r s a ha
    have h0 := v_sq_sub_ge (v := v) hB.int hB.dvd ha
    have h1 : ((1 - 1 : ℤ) : WithTop ℤ) ≤ v (2 * (a : K)) := by
      have := hB.int (2 * a)
      simpa using this
    have hb := (jetGerm_sq_bd (v := v) (a := (a : K)) (β := β) (A := 1) (by norm_num)
      (by simpa [hβ] using h0) h1).pow ((r : ℕ) + (s : ℕ))
    simp only [qShiftFam, polyGerms, LinearMap.pi_apply]
    rw [jetGerm_pow]
    simpa using hb
  have hshift : ∀ r s : Fin h,
      (((conf.netC p ρ - J) + (r : ℕ) + (s : ℕ) : ℤ) : WithTop ℤ) ≤
        v (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
          (qShiftFam (Polynomial.X ^ 2) β h) r s) := by
    intro r s
    have e1 := classFormG_val (J := J) hB hΩ hc (Γ := qShiftFam (Polynomial.X ^ 2) β h r s)
      (W := (((r : ℕ) + (s : ℕ) : ℕ) : ℤ))
      (fun a ha => hbd r s a (Or.inl (Conf.mem_cls.mp ha).2))
    have e2 := classFormG_val (J := J) hB' hΩ hc (Γ := qShiftFam (Polynomial.X ^ 2) β h r s)
      (W := (((r : ℕ) + (s : ℕ) : ℕ) : ℤ))
      (fun a ha => hbd r s a (Or.inr (Conf.mem_cls.mp ha).2))
    rw [← hsym] at e2
    have e3 : (((conf.netC p ρ - J) + (r : ℕ) + (s : ℕ) : ℤ) : WithTop ℤ) ≤
        min (v (classFormG conf J Ω c p ρ (qShiftFam (Polynomial.X ^ 2) β h r s)))
          (v (classFormG conf J Ω c p (-ρ) (qShiftFam (Polynomial.X ^ 2) β h r s))) := by
      refine le_min (le_trans (WithTop.coe_le_coe.mpr ?_) e1)
        (le_trans (WithTop.coe_le_coe.mpr ?_) e2)
      · push_cast; omega
      · push_cast; omega
    refine le_trans e3 ?_
    have := AddValuation.map_add v
      (classFormG conf J Ω c p ρ (qShiftFam (Polynomial.X ^ 2) β h r s))
      (classFormG conf J Ω c p (-ρ) (qShiftFam (Polynomial.X ^ 2) β h r s))
    simpa [gramG] using this
  have hrel : MinorRel v (fun i : Fin h => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
        (qShiftFam (Polynomial.X ^ 2) β h)) :=
    MinorRel.lin_of_entries (m := h) _ _ hshift
      (fun j hj f g => det_zero_of_card_lt (v := v) hj _ f g)
  rw [gram_pow_q _ (Polynomial.X ^ 2) β h]
  have hβint : 0 ≤ v β := hB.int _
  exact MinorRelOn.mul_integral (Umat_nonneg hB.int hβint h) (fun r s => by
    rw [Matrix.transpose_apply]; exact Umat_nonneg hB.int hβint h s r) hrel

/-- **The ramified class `0`** (both signs in one x-class): entries `≥ N₀ − J + 2 (r + s)`, rungs
`N₀ − J + 4 i`, `N₀` the net order over both signs (F1 Thm 3.1 (7)). -/
theorem reflRamified_minorRel {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ}
    (hB : Bulk v conf p 0) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) (h : ℕ) :
    MinorRel v (fun i : Fin h => (conf.netC p 0 - J) + 2 * ((i : ℕ) : ℤ) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p 0) (qFam (Polynomial.X ^ 2) h)) := by
  have hbd : ∀ (r s : Fin h) (a : ℤ), a % (p : ℤ) = 0 % (p : ℤ) →
      Bd v (2 * (((r : ℕ) : ℤ) + ((s : ℕ) : ℤ))) (qFam (Polynomial.X ^ 2) h r s a) := by
    intro r s a ha
    have hv1 := hB.dvd a 0 ha
    rw [sub_zero] at hv1
    have h0 : ((2 : ℤ) : WithTop ℤ) ≤ v ((a : K) ^ 2 - ((0 : K))) := by
      rw [sub_zero]
      have := v_pow_ge (v := v) (x := (a : K)) (by simpa using hv1) 2
      simpa using this
    have h1 : (((2 : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ v (2 * (a : K)) := by
      rw [AddValuation.map_mul]
      have h2 : (0 : WithTop ℤ) ≤ v (2 : K) := by
        have := hB.int 2
        simpa using this
      have : ((1 : ℤ) : WithTop ℤ) ≤ v (a : K) := by simpa using hv1
      simpa using le_trans this (le_add_of_nonneg_left h2)
    have hb := (jetGerm_sq_bd (v := v) (a := (a : K)) (β := 0) (A := 2) le_rfl
      (by simpa using h0) h1).pow ((r : ℕ) + (s : ℕ))
    simp only [qFam, polyGerms, LinearMap.pi_apply, map_zero, sub_zero] at hb ⊢
    rw [jetGerm_pow]
    refine Bd.mono hb ?_
    push_cast
    omega
  refine MinorRel.of_entries (m := h) _ (fun i : ℕ => 2 * (i : ℤ)) (fun i : ℕ => 2 * (i : ℤ))
    (fun a b hab => by simp only; omega) (fun a b hab => by simp only; omega) _ (fun r s => ?_)
    (fun j hj f g => det_zero_of_card_lt (v := v) hj _ f g)
  have := classFormG_val (J := J) hB hΩ hc (Γ := qFam (Polynomial.X ^ 2) h r s)
    (W := 2 * (((r : ℕ) : ℤ) + ((s : ℕ) : ℤ)))
    (fun a ha => hbd r s a (Conf.mem_cls.mp ha).2)
  refine le_trans (WithTop.coe_le_coe.mpr ?_) this
  omega

end Refl


/-! ### Reflected node families: the configuration, the glue with `δ(C)` (spec A5) -/

section FamRefl

open Finset

/-- **The configuration of a reflected family** at scale `n` (spec A5): the points `±j`, `j/n` in the
support, with symmetric orders `ord (±j) = profile (j/n)`, the centre `0` with the order
`centerOrder` (when given), and the windows `N_a = k₀ − 1 − a` of the one-sided sum `Σ_{x ≥ k₀}`
(Liu: `R` odd, one-sided in `x`). -/
def Conf.ofFamilyRefl (F : NodeFamily) (n : ℕ) : Conf where
  pts := (Conf.ofFamilyPos F n).pts ∪ (Conf.ofFamilyPos F n).pts.map (Equiv.neg ℤ).toEmbedding ∪
    (match F.centerOrder with | some _ => {0} | none => ∅)
  ord a := if a = 0 then F.centerOrder.getD 0 else F.profile (|(a : ℚ)| / n)
  win a := (F.k0 n - 1 - a).toNat

/-- The orders of the reflected configuration are symmetric (`R(−x) = ± R(x)`). -/
lemma Conf.ofFamilyRefl_ord_neg (F : NodeFamily) (n : ℕ) (a : ℤ) :
    (Conf.ofFamilyRefl F n).ord (-a) = (Conf.ofFamilyRefl F n).ord a := by
  simp [Conf.ofFamilyRefl]

/-- The points of a reflected family with start lie at positive positions. -/
lemma ofFamilyPos_pos (F : NodeFamily) (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n : ℕ} (hn : 0 < n)
    {j : ℤ} (hj : j ∈ (Conf.ofFamilyPos F n).pts) : 0 < j := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨s, hs, h1, _⟩ := (Conf.mem_pts_ofFamilyPos F hn j).mp hj
  have h0 := hpos s hs
  by_contra hh
  push Not at hh
  have : (j : ℚ) ≤ 0 := by exact_mod_cast hh
  have : (j : ℚ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hn'.le
  linarith

/-- The class sum of the profile over the lattice points of the class `ρ mod p`. -/
def NodeFamily.latSum (F : NodeFamily) (n p : ℕ) (ρ : ℤ) : ℤ :=
  ∑ j ∈ (Conf.ofFamilyPos F n).cls p ρ, F.profile ((j : ℚ) / n)

lemma emod_neg_iff (p : ℕ) (j r : ℤ) : (-j) % (p : ℤ) = r % (p : ℤ) ↔ j % (p : ℤ) = (-r) % (p : ℤ) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  have : -j - r = -(j - -r) := by ring
  rw [this, dvd_neg]

/-- **The net order of an x-class of the reflected configuration**: the lattice sums of the classes
`r` and `−r`, plus the centre order when `p ∣ r`. -/
theorem netC_ofFamilyRefl_eq (F : NodeFamily) (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ}
    (hn : 0 < n) (r : ℤ) :
    (Conf.ofFamilyRefl F n).netC p r =
      F.latSum n p r + F.latSum n p (-r) + (if (p : ℤ) ∣ r then F.centerOrder.getD 0 else 0) := by
  classical
  set L := Conf.ofFamilyPos F n with hL
  have hposL : ∀ j ∈ L.pts, 0 < j := fun j hj => ofFamilyPos_pos F hpos hn hj
  set Z : Finset ℤ := (match F.centerOrder with | some _ => {0} | none => ∅) with hZ
  have hd1 : Disjoint L.pts (L.pts.map (Equiv.neg ℤ).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
    have := hposL _ ha
    have := hposL _ hb'
    simp at *
    omega
  have hd2 : Disjoint (L.pts ∪ L.pts.map (Equiv.neg ℤ).toEmbedding) Z := by
    rw [Finset.disjoint_left]
    intro a ha hz
    have h0 : a = 0 := by
      rw [hZ] at hz
      cases hc : F.centerOrder <;> simp_all
    subst h0
    rcases Finset.mem_union.mp ha with h | h
    · have := hposL _ h; omega
    · obtain ⟨b, hb', hb⟩ := Finset.mem_map.mp h
      have := hposL _ hb'
      simp at hb
      omega
  unfold Conf.netC Conf.cls
  rw [Finset.sum_filter]
  show ∑ a ∈ (L.pts ∪ L.pts.map (Equiv.neg ℤ).toEmbedding ∪ Z),
    (if a % (p : ℤ) = r % (p : ℤ) then (Conf.ofFamilyRefl F n).ord a else 0) = _
  rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_map]
  have p1 : ∑ a ∈ L.pts, (if a % (p : ℤ) = r % (p : ℤ) then (Conf.ofFamilyRefl F n).ord a else 0) =
      F.latSum n p r := by
    unfold NodeFamily.latSum Conf.cls
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs
    · have hj0 : 0 < j := hposL j hj
      have : (j : ℤ) ≠ 0 := hj0.ne'
      simp only [Conf.ofFamilyRefl, if_neg this]
      congr 2
      rw [abs_of_pos (by exact_mod_cast hj0)]
    · rfl
  have p2 : ∑ a ∈ L.pts, (if (Equiv.neg ℤ).toEmbedding a % (p : ℤ) = r % (p : ℤ) then
      (Conf.ofFamilyRefl F n).ord ((Equiv.neg ℤ).toEmbedding a) else 0) = F.latSum n p (-r) := by
    unfold NodeFamily.latSum Conf.cls
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := hposL j hj
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply]
    by_cases hc : j % (p : ℤ) = (-r) % (p : ℤ)
    · rw [if_pos ((emod_neg_iff p j r).mpr hc), if_pos hc, Conf.ofFamilyRefl_ord_neg]
      have : (j : ℤ) ≠ 0 := hj0.ne'
      simp only [Conf.ofFamilyRefl, if_neg this]
      congr 2
      rw [abs_of_pos (by exact_mod_cast hj0)]
    · rw [if_neg (fun h => hc ((emod_neg_iff p j r).mp h)), if_neg hc]
  have p3 : ∑ a ∈ Z, (if a % (p : ℤ) = r % (p : ℤ) then (Conf.ofFamilyRefl F n).ord a else 0) =
      (if (p : ℤ) ∣ r then F.centerOrder.getD 0 else 0) := by
    have hiff : (0 : ℤ) % (p : ℤ) = r % (p : ℤ) ↔ (p : ℤ) ∣ r := by
      rw [Int.zero_emod, eq_comm, ← Int.dvd_iff_emod_eq_zero]
    rw [hZ]
    cases hc : F.centerOrder with
    | none => simp
    | some c =>
      simp only [Finset.sum_singleton, Conf.ofFamilyRefl, hc]
      by_cases hd : (p : ℤ) ∣ r
      · rw [if_pos (hiff.mpr hd), if_pos hd]; simp
      · rw [if_neg (fun h => hd (hiff.mp h)), if_neg hd]
  rw [p1, p2, p3]

end FamRefl


/-! ### The glue with the datum `δ(C)` of a reflected family -/

section DatumGlue

open Finset

lemma lat_iff (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (ρ j : ℤ) :
    j ∈ (Conf.ofFamilyPos F n).cls p ρ ↔
      ((j : ℚ) / n) ∈ F.support ∧ ((j : ℚ) / n) ∈ Cls1 ((ρ : ℚ) / n) ((p : ℚ) / n) := by
  rw [Conf.mem_cls, Conf.mem_pts_ofFamilyPos F hn, mem_Cls1_div_iff hn hp]
  refine and_congr_right fun _ => ?_
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

lemma exists_lat_of_Cls1 (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (ρ : ℤ) {y : ℚ}
    (hy : y ∈ F.support) (hc : y ∈ Cls1 ((ρ : ℚ) / n) ((p : ℚ) / n)) :
    ∃ j ∈ (Conf.ofFamilyPos F n).cls p ρ, y = (j : ℚ) / n := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨k, hk⟩ := hc
  have hyj : y = (((ρ + (p : ℤ) * k : ℤ)) : ℚ) / n := by
    rw [hk]; push_cast; field_simp
  refine ⟨ρ + (p : ℤ) * k, ?_, hyj⟩
  rw [lat_iff F hn hp, ← hyj]
  exact ⟨hy, ⟨k, hk⟩⟩

/-- **The net order of the datum of a reflected class** is the lattice sum over the union of the classes
`r` and `−r` (`Cls true β x = Cls1 β x ∪ Cls1 (−β) x`). -/
theorem datum_netOrder_refl_union (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (r : ℤ) :
    (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder =
      ∑ j ∈ (Conf.ofFamilyPos F n).cls p r ∪ (Conf.ofFamilyPos F n).cls p (-r),
        F.profile ((j : ℚ) / n) := by
  classical
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set x : ℚ := (p : ℚ) / n with hxdef
  obtain ⟨b, hb⟩ : ∃ b, b = rep F.reflection x ((r : ℚ) / n) := ⟨_, rfl⟩
  have hdat : F.datum n x ((r : ℚ) / n) = F.datumAt n x b := by
    rw [hb]; rfl
  rw [hdat, NodeDatum.netOrder_eq_sum, NodeFamily.orderList_datumAt F hx n b]
  have hsum : ((((F.classNodes hx b).sort (· ≤ ·)).map F.profile).sum) =
      ∑ y ∈ F.classNodes hx b, F.profile y := by
    rw [(List.Perm.map F.profile (Finset.sort_perm_toList (F.classNodes hx b) (· ≤ ·))).sum_eq,
      Finset.sum_map_toList]
  rw [hsum]
  have hb' : b = rep true x ((r : ℚ) / n) := by rw [hb, hF]
  have hclsb : ∀ y : ℚ, y ∈ Cls F.reflection b x ↔
      (y ∈ Cls1 ((r : ℚ) / n) x ∨ y ∈ Cls1 (((-r : ℤ) : ℚ) / n) x) := by
    intro y
    have h1 : rep true x b = rep true x ((r : ℚ) / n) := by
      rw [hb']; exact rep_of_mem_Lab hx true (rep_mem_Lab hx true _)
    rw [hF, mem_Cls_iff hx true y b, h1, ← mem_Cls_iff hx true y ((r : ℚ) / n), Cls_true]
    have e : (((-r : ℤ) : ℚ) / n) = -((r : ℚ) / n) := by push_cast; ring
    rw [e]
    simp only [Set.mem_union]
  have hinj : Function.Injective (fun j : ℤ => (j : ℚ) / n) := by
    intro j j' h
    have := (div_left_inj' hn'.ne').mp h
    exact_mod_cast this
  set U := (Conf.ofFamilyPos F n).cls p r ∪ (Conf.ofFamilyPos F n).cls p (-r) with hU
  set T : Finset ℚ := U.image (fun j : ℤ => (j : ℚ) / n) with hT
  have h1 : ∑ j ∈ U, F.profile ((j : ℚ) / n) = ∑ y ∈ T, F.profile y := by
    rw [hT, Finset.sum_image (fun a _ c _ h => hinj h)]
  have hsub : T ⊆ F.classNodes hx b := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨hsup, hcl⟩ := (lat_iff F hn hp r j).mp hj
      obtain ⟨w, hw, hw1, hw2⟩ := F.exists_window_of_mem_support hsup
      rw [NodeFamily.mem_classNodes]
      exact ⟨w, hw, (hclsb _).mpr (Or.inl hcl), hw1, hw2⟩
    · obtain ⟨hsup, hcl⟩ := (lat_iff F hn hp (-r) j).mp hj
      obtain ⟨w, hw, hw1, hw2⟩ := F.exists_window_of_mem_support hsup
      rw [NodeFamily.mem_classNodes]
      exact ⟨w, hw, (hclsb _).mpr (Or.inr hcl), hw1, hw2⟩
  have hzero : ∀ y ∈ F.classNodes hx b, y ∉ T → F.profile y = 0 := by
    intro y hy hyT
    apply profile_eq_zero_of_notMem
    intro hsup
    apply hyT
    obtain ⟨w, hw, hycls, -, -⟩ := (NodeFamily.mem_classNodes F hx b y).mp hy
    rcases (hclsb y).mp hycls with hc | hc
    · obtain ⟨j, hj, hyj⟩ := exists_lat_of_Cls1 F hn hp r hsup hc
      exact Finset.mem_image.mpr ⟨j, Finset.mem_union_left _ hj, hyj.symm⟩
    · obtain ⟨j, hj, hyj⟩ := exists_lat_of_Cls1 F hn hp (-r) hsup hc
      exact Finset.mem_image.mpr ⟨j, Finset.mem_union_right _ hj, hyj.symm⟩
  rw [h1]
  exact (Finset.sum_subset hsub hzero).symm

/-- Generic y-class (`p ∤ 2r`): `netOrder δ(C) = Σ_{class r} + Σ_{class −r}`. -/
theorem datum_netOrder_refl_gen (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) :
    (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder = F.latSum n p r + F.latSum n p (-r) := by
  rw [datum_netOrder_refl_union F hF hn hp r]
  unfold NodeFamily.latSum
  refine Finset.sum_union ?_
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [Conf.mem_cls] at h1 h2
  apply hr
  have h3 : j % (p : ℤ) = r % (p : ℤ) := h1.2
  have h4 : j % (p : ℤ) = (-r) % (p : ℤ) := h2.2
  have h5 : r % (p : ℤ) = (-r) % (p : ℤ) := h3.symm.trans h4
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero] at h5
  have : r - -r = 2 * r := by ring
  rwa [this] at h5

/-- Ramified class `0`: `netOrder δ(C) = Σ_{k ≥ 1} ord (kp)` (one-sided count). -/
theorem datum_netOrder_refl_ram (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) :
    (F.datum n ((p : ℚ) / n) 0).netOrder = F.latSum n p 0 := by
  have := datum_netOrder_refl_union F hF hn hp 0
  simp only [Int.cast_zero, zero_div, neg_zero, Finset.union_self] at this
  rw [this]
  rfl

/-- The net order `n₀ = ε₀ + 2 Σ_{k ≥ 1} ord (kp)` of the ramified class (F1 Thm 3.1 (7)). -/
def NodeFamily.n0 (F : NodeFamily) (n p : ℕ) : ℤ :=
  F.centerOrder.getD 0 + 2 * (F.datum n ((p : ℚ) / n) 0).netOrder

/-- **Glue, x-class `r`** (`p ∤ 2r`): the net order of the x-class of the reflected configuration is
the net order of the datum `δ(C)` of its y-class. -/
theorem netC_ofFamilyRefl (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) :
    (Conf.ofFamilyRefl F n).netC p r = (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder := by
  have hr' : ¬ (p : ℤ) ∣ r := fun h => hr (dvd_mul_of_dvd_right h 2)
  rw [netC_ofFamilyRefl_eq F hpos hn r, datum_netOrder_refl_gen F hF hn hp r hr, if_neg hr']
  ring

/-- **Glue, ramified class `0`**: `N₀ = n₀`. -/
theorem netC_ofFamilyRefl_ram (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    (Conf.ofFamilyRefl F n).netC p 0 = F.n0 n p := by
  rw [netC_ofFamilyRefl_eq F hpos hn 0, NodeFamily.n0, datum_netOrder_refl_ram F hF hn hp]
  simp only [neg_zero, dvd_zero, if_true]
  ring

/-- The class matrix of the reflected family, y-class `r` (two x-classes `r`, `−r`), basis `X^{2(a+b)}`. -/
def NodeFamily.reflMat (F : NodeFamily) (n p : ℕ) (r : ℤ) {K : Type*} [Field K] (Ω : ℤ → ℕ → K)
    (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  gramG (classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p r +
    classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p (-r)) (qFam (Polynomial.X ^ 2) h)

/-- The class matrix of the ramified class `0`. -/
def NodeFamily.reflMatRam (F : NodeFamily) (n p : ℕ) {K : Type*} [Field K] (Ω : ℤ → ℕ → K)
    (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  gramG (classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p 0) (qFam (Polynomial.X ^ 2) h)

/-- **Row L1 on a generic reflected y-class**: rungs `e + 2i`, `e = netOrder δ(C) − J`. -/
theorem ur_L1_refl {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    (hF : F.reflection = true) (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J) h)
      (F.reflMat n p r Ω h) := by
  have hsym : (Conf.ofFamilyRefl F n).netC p r = (Conf.ofFamilyRefl F n).netC p (-r) := by
    rw [netC_ofFamilyRefl_eq F hpos hn r, netC_ofFamilyRefl_eq F hpos hn (-r)]
    simp only [neg_neg, dvd_neg]
    ring
  have := reflHankel_minorRel (J := F.J) hB hB' hsym hΩ hc h
  rw [netC_ofFamilyRefl F hF hpos hn hp r hr] at this
  exact rungRel_lin _ _ this

/-- **Row L1 at the ramified class `0`**: rungs `e₀ + 4i` with `e₀ = n₀ − J`, `n₀ = ε₀ + 2 Σ_{k≥1} ord (kp)`
(F1 Thm 3.1 (7); this corrects the schema's `netOrder − J` there, spec §3.1). -/
theorem ur_L1_ramified {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    (hF : F.reflection = true) (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ) (hB : Bulk v (Conf.ofFamilyRefl F n) p 0)
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin4 (F.n0 n p - F.J) h) (F.reflMatRam n p Ω h) := by
  have := reflRamified_minorRel (J := F.J) hB hΩ hc h
  have e : (fun i : Fin h => (Conf.ofFamilyRefl F n).netC p 0 - F.J + 2 * ((i : ℕ) : ℤ) +
      2 * ((i : ℕ) : ℤ)) = fun i : Fin h => (F.n0 n p - F.J) + 4 * ((i : ℕ) : ℤ) := by
    funext i
    rw [netC_ofFamilyRefl_ram F hF hpos hn hp]
    ring
  rw [e] at this
  exact rungRel_lin4 _ _ this

end DatumGlue

/-! ### Mirror sums (FLSZ, spec A6) -/

section Mirror

variable {K : Type*} [Field K]

/-- The reflected configuration of the mirror sum `Σ_{x ≤ −k₀}`: the points `−b`, orders `ord (−a)`,
windows `N_a = k₀ − 1 − a` of the reflected sum `Σ_{x' ≥ k₀}`. -/
def Conf.mirror (conf : Conf) (k₀ : ℤ) : Conf where
  pts := conf.pts.map (Equiv.neg ℤ).toEmbedding
  ord a := conf.ord (-a)
  win a := (k₀ - 1 - a).toNat

/-- The series `f (−u)`. -/
def flipSeries (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun i => (-1 : K) ^ i * PowerSeries.coeff i f

/-- Reflection of a test function in germs: the germ of `g (−x)` at `a` is the germ of `g` at `−a`
composed with `u ↦ −u`. -/
def reflectGerm : Germs K →ₗ[K] Germs K where
  toFun Γ a := flipSeries (Γ (-a))
  map_add' Γ Γ' := by
    ext a i
    simp [flipSeries, mul_add]
  map_smul' c Γ := by
    ext a i
    simp [flipSeries]
    ring

/-- **The mirror form** (FLSZ, spec A6): the one-sided form of `conf` plus `ε` times the one-sided
form of the reflected configuration (`Σ_{x ≥ k₀} + ε Σ_{x ≤ −k₀}`), on the reflected test function. -/
def mirrorFormG (conf : Conf) (k₀ : ℤ) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (Ω' : ℤ → ℕ → K)
    (c' : ℤ → K) (ε : K) : Germs K →ₗ[K] K :=
  pointFormG conf J Ω c + ε • (pointFormG (conf.mirror k₀) J Ω' c' ∘ₗ reflectGerm)

end Mirror


/-! ### Dead classes of a reflected family, the guards of row L2 -/

section Dead

open Finset

lemma Conf.mem_pts_ofFamilyRefl (F : NodeFamily) (n : ℕ) (a : ℤ) :
    a ∈ (Conf.ofFamilyRefl F n).pts ↔
      a ∈ (Conf.ofFamilyPos F n).pts ∨ -a ∈ (Conf.ofFamilyPos F n).pts ∨
        (a = 0 ∧ F.centerOrder.isSome = true) := by
  show a ∈ (Conf.ofFamilyPos F n).pts ∪ (Conf.ofFamilyPos F n).pts.map (Equiv.neg ℤ).toEmbedding ∪
    (match F.centerOrder with | some _ => {0} | none => ∅) ↔ _
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_map_equiv]
  simp only [Equiv.neg_symm, Equiv.neg_apply]
  cases hc : F.centerOrder <;> simp [or_assoc]

lemma Conf.ord_ofFamilyRefl_of_ne (F : NodeFamily) (n : ℕ) {a : ℤ} (ha : a ≠ 0) :
    (Conf.ofFamilyRefl F n).ord a = F.profile (((|a| : ℤ) : ℚ) / n) := by
  simp [Conf.ofFamilyRefl, ha, Int.cast_abs]

/-- **Dead class of a reflected family** (generic y-class, `p ∤ r`): the geometric dead condition on the
pole nodes `y ∈ Cls true β x` is `N_a < p` for the window of every pole of the two x-classes `r`, `−r`
(`hnc`: net poles are the pole-segment points). -/
theorem NodeFamily.dead_iff_win_refl (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hnc : ∀ y ∈ F.poleSupport, F.profile y < 0) (r : ℤ) (hr : ¬ (p : ℤ) ∣ r) :
    F.DeadProp ((p : ℚ) / n) ((r : ℚ) / n) ↔
      ∃ A0, F.start = some A0 ∧ ∀ a ∈ (Conf.ofFamilyRefl F n).cls p r ∪ (Conf.ofFamilyRefl F n).cls p (-r),
        (Conf.ofFamilyRefl F n).ord a < 0 → (Conf.ofFamilyRefl F n).win a < p := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  rw [NodeFamily.deadProp_iff_geometric F hx]
  refine exists_congr fun A0 => and_congr_right fun hs => ?_
  rw [hF, Cls_true]
  have hnegr : (((-r : ℤ) : ℚ) / n) = -((r : ℚ) / n) := by push_cast; ring
  have hwin : ∀ j : ℤ, (Conf.ofFamilyRefl F n).win (-j) < p ↔ (j : ℚ) / n + A0 < (p : ℚ) / n := by
    intro j
    show (F.k0 n - 1 - -j).toNat < p ↔ _
    unfold NodeFamily.k0
    rw [hs]
    simp only
    rw [← win_lt_iff hn hp A0 j]
    congr 2
    ring
  constructor
  · intro h a ha hord
    have hapts : a ∈ (Conf.ofFamilyRefl F n).pts := by
      rcases Finset.mem_union.mp ha with h1 | h1 <;> exact (Conf.mem_cls.mp h1).1
    have hmod : a % (p : ℤ) = r % (p : ℤ) ∨ a % (p : ℤ) = (-r) % (p : ℤ) := by
      rcases Finset.mem_union.mp ha with h1 | h1
      · exact Or.inl (Conf.mem_cls.mp h1).2
      · exact Or.inr (Conf.mem_cls.mp h1).2
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hr
      rcases hmod with h1 | h1
      · rw [Int.zero_emod, eq_comm, ← Int.dvd_iff_emod_eq_zero] at h1
        exact h1
      · rw [Int.zero_emod, eq_comm, ← Int.dvd_iff_emod_eq_zero] at h1
        simpa using h1
    have hjL : |a| ∈ (Conf.ofFamilyPos F n).pts := by
      rcases (Conf.mem_pts_ofFamilyRefl F n a).mp hapts with h1 | h1 | h1
      · rwa [abs_of_pos (ofFamilyPos_pos F hpos hn h1)]
      · have := ofFamilyPos_pos F hpos hn h1
        rwa [abs_of_nonpos (by omega)]
      · exact absurd h1.1 ha0
    have hcl : |a| ∈ (Conf.ofFamilyPos F n).cls p r ∨ |a| ∈ (Conf.ofFamilyPos F n).cls p (-r) := by
      rcases abs_choice a with e | e
      · rw [e] at hjL ⊢
        rcases hmod with h1 | h1
        · exact Or.inl (Conf.mem_cls.mpr ⟨hjL, h1⟩)
        · exact Or.inr (Conf.mem_cls.mpr ⟨hjL, h1⟩)
      · rw [e] at hjL ⊢
        rcases hmod with h1 | h1
        · exact Or.inr (Conf.mem_cls.mpr ⟨hjL, (emod_neg_iff p a (-r)).mpr (by rw [neg_neg]; exact h1)⟩)
        · exact Or.inl (Conf.mem_cls.mpr ⟨hjL, (emod_neg_iff p a r).mpr h1⟩)
    have hord' : F.profile (((|a| : ℤ) : ℚ) / n) < 0 := by
      rwa [Conf.ord_ofFamilyRefl_of_ne F n ha0] at hord
    have hycl : (((|a| : ℤ) : ℚ) / n) ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∨
        (((|a| : ℤ) : ℚ) / n) ∈ Cls1 (-((r : ℚ) / n)) ((p : ℚ) / n) := by
      rcases hcl with h2 | h2
      · exact Or.inl ((lat_iff F hn hp r _).mp h2).2
      · refine Or.inr ?_
        have := ((lat_iff F hn hp (-r) _).mp h2).2
        rwa [hnegr] at this
    have hpole : (((|a| : ℤ) : ℚ) / n) ∈ F.poleSupport :=
      F.mem_poleSupport_of_profile_neg hord'
    have h3 := h _ ⟨hycl, hpole⟩
    have h4 := (hwin |a|).mpr h3
    have h5 : (Conf.ofFamilyRefl F n).win a ≤ (Conf.ofFamilyRefl F n).win (-|a|) := by
      have := neg_le_abs a
      show (F.k0 n - 1 - a).toNat ≤ (F.k0 n - 1 - -|a|).toNat
      omega
    exact lt_of_le_of_lt h5 h4
  · intro h y ⟨hy, hpole⟩
    have hsup : y ∈ F.support := by
      obtain ⟨s, hs', _, h1, h2⟩ := hpole
      exact ⟨s, hs', h1, h2⟩
    obtain ⟨j, hjcl, hyj⟩ : ∃ j : ℤ, (j ∈ (Conf.ofFamilyPos F n).cls p r ∨
        j ∈ (Conf.ofFamilyPos F n).cls p (-r)) ∧ y = (j : ℚ) / n := by
      rcases hy with hy | hy
      · obtain ⟨j, hj, hyj⟩ := exists_lat_of_Cls1 F hn hp r hsup hy
        exact ⟨j, Or.inl hj, hyj⟩
      · rw [← hnegr] at hy
        obtain ⟨j, hj, hyj⟩ := exists_lat_of_Cls1 F hn hp (-r) hsup hy
        exact ⟨j, Or.inr hj, hyj⟩
    rw [hyj] at hpole ⊢
    have hjpts : j ∈ (Conf.ofFamilyPos F n).pts := by
      rcases hjcl with h2 | h2 <;> exact (Conf.mem_cls.mp h2).1
    have hnegpts : (-j) ∈ (Conf.ofFamilyRefl F n).pts :=
      (Conf.mem_pts_ofFamilyRefl F n _).mpr (Or.inr (Or.inl (by simpa using hjpts)))
    have hmem : (-j) ∈ (Conf.ofFamilyRefl F n).cls p r ∪ (Conf.ofFamilyRefl F n).cls p (-r) := by
      rcases hjcl with h2 | h2
      · exact Finset.mem_union_right _ (Conf.mem_cls.mpr ⟨hnegpts,
          (emod_neg_iff p j (-r)).mpr (by rw [neg_neg]; exact (Conf.mem_cls.mp h2).2)⟩)
      · exact Finset.mem_union_left _ (Conf.mem_cls.mpr ⟨hnegpts,
          (emod_neg_iff p j r).mpr (Conf.mem_cls.mp h2).2⟩)
    have hord : (Conf.ofFamilyRefl F n).ord (-j) < 0 := by
      have hj0 : 0 < j := ofFamilyPos_pos F hpos hn hjpts
      have hne : -j ≠ 0 := by omega
      rw [Conf.ord_ofFamilyRefl_of_ne F n hne, abs_neg, abs_of_pos hj0]
      exact hnc _ hpole
    exact (hwin j).mp (h (-j) hmem hord)

/-- The guards of row L2 on a reflected family (spec A5): `R` odd (symmetric orders, odd total order),
`z = 1`, decaying (no polynomial part for test functions of degree `≤ d`). -/
structure NodeFamily.GuardL2 (F : NodeFamily) (n d : ℕ) : Prop where
  odd : Odd (∑ b ∈ (Conf.ofFamilyRefl F n).pts, (Conf.ofFamilyRefl F n).ord b)
  unitTwist : F.twist.bind Coef.val? = none ∨ F.twist.bind Coef.val? = some 1
  decaying : (Conf.ofFamilyRefl F n).Decaying (K := ℚ) F.J d

end Dead

end

end CatalanCore.Uniform.Content.Generic.UR
