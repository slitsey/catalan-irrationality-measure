module

public import CatalanCore.Uniform.Content.Generic.UR.RowL2Bridge
public import CatalanCore.Uniform.Content.Generic.UR.FamilyRankRefl

@[expose] public section

/-!
# Row L2 (row C31): reflected, parity classes, rungs `e + 1 + 4⌊i/2⌋`

Schema §3 (R2), row L2 ([ADD] Prop A.1, [MP] M.1 repair): the family is reflected and the window
counts `c_T(β) = #{y ∈ C : y ≤ T}` are all even, or all odd with even order at `β`; the rungs are the
double rungs `e + 1 + 4⌊i/2⌋` (each value twice, spacing four between pairs), `e = net order − J`.

Read from `δ(C)`: `reflection` (family), the window counts `wins.cnt` (through `cumCounts`) and the
count `lowCnt` of the class points in `(0, T_min]`, the order at `β` (`baseOrder`), `J`, `netOrder`, and
the class rank for the truncation.  The parity is read at every positive threshold (`RowL2Win`:
`lowCnt` at the least threshold, `lowCnt + cumCounts` at the others); the start `A₀` is a threshold.
No threshold is assumed to be `0`.

`ur_L2` is proved on the class form of the reflected family (`NodeFamily.reflMat`), with no hypothesis
standing for the row theorem: the parity of the window counts gives the mirror symmetry of the x-class
(`RowL2Bridge`), the symmetry gives the vanishing of the leading part of the entries of even degree in the
shifted basis (`RowL2Core`: graded congruences `RowL2Cong`, the harmonic weights `c_{σ,l}` as `hrat` at
the two mirror poles), and the entries give the rungs through `MinorRel.of_entries`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic

/-- The guard of L2: reflected, `Parity` of the level counts (at every positive threshold and the
start), and the case conditions of the family `F.L2Case` (no character, twist none or `1`, `R` odd).
It is the condition of the L2 branch of `baseRungs`. -/
def guardL2 (F : NodeFamily) (d : NodeDatum) : Prop :=
  F.reflection = true ∧ d.Parity ∧ F.L2Case

/-- Row L2: the rungs `e + 1 + 4⌊i/2⌋`, `i < listLen`. -/
def rungsL2 (F : NodeFamily) (d : NodeDatum) (h : ℕ) : List ℤ := lin2 d.level (listLen F d h)

/-- Row L2 of the local table. -/
def rowL2 : LocalRow := { guard := guardL2, rungs := rungsL2 }

theorem rungsL2_length (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (rungsL2 F d h).length = listLen F d h := by
  simp [rungsL2, lin2]

/-- The `i`-th rung is `e + 1 + 4⌊i/2⌋`. -/
theorem rungsL2_getElem (F : NodeFamily) (d : NodeDatum) (h i : ℕ)
    (hi : i < (rungsL2 F d h).length) :
    (rungsL2 F d h)[i] = d.level + 1 + 4 * ((i / 2 : ℕ) : ℤ) :=
  getElem_ariL _ _ _ hi

/-- **Double rungs**: the rungs `2j` and `2j + 1` are equal (the pair shift of [ADD] Prop A.1). -/
theorem rungsL2_pair (F : NodeFamily) (d : NodeDatum) (h j : ℕ)
    (hj : 2 * j + 1 < (rungsL2 F d h).length) :
    (rungsL2 F d h)[2 * j + 1] = (rungsL2 F d h)[2 * j]'(by omega) := by
  rw [rungsL2_getElem F d h (2 * j + 1) hj, rungsL2_getElem F d h (2 * j) (by omega)]
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j) / 2 = j := by omega
  rw [h1, h2]

/-- Consecutive pairs differ by four. -/
theorem rungsL2_pair_step (F : NodeFamily) (d : NodeDatum) (h j : ℕ)
    (hj : 2 * j + 2 < (rungsL2 F d h).length) :
    (rungsL2 F d h)[2 * j + 2] = (rungsL2 F d h)[2 * j]'(by omega) + 4 := by
  rw [rungsL2_getElem F d h (2 * j + 2) hj, rungsL2_getElem F d h (2 * j) (by omega)]
  have h1 : (2 * j + 2) / 2 = j + 1 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  rw [h1, h2]
  push_cast
  ring

/-- **Closed count** `n(v) = min(m, 2(⌊(v − e − 1)/4⌋ + 1))` for `v ≥ e + 1`, `0` below. -/
theorem rungsL2_rcnt (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rcnt (rungsL2 F d h) v = min (listLen F d h) (k2 d.level v) :=
  rcnt_lin2 _ _ _

/-- **Closed sum** `s(v) = 2(q(e+1) + 2q(q−1)) + (k mod 2)(e + 1 + 4q)`, `k = n(v)`, `q = ⌊k/2⌋`. -/
theorem rungsL2_rsum (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rsum (rungsL2 F d h) v = s2 d.level (rcnt (rungsL2 F d h) v) := by
  rw [rungsL2_rcnt]
  exact rsum_lin2 _ _ _

/-- The first `2q` double rungs have the same sum as the first `2q` rungs of L1: the two rows differ
only inside a pair. -/
theorem s2_two_mul (e : ℤ) (q : ℕ) :
    s2 e (2 * q) = ((2 * q : ℕ) : ℤ) * e + ((2 * q : ℕ) : ℤ) * (((2 * q : ℕ) : ℤ) - 1) := by
  have h1 : (2 * q) / 2 = q := by omega
  have h2 : (2 * q) % 2 = 0 := by omega
  simp only [s2, h1, h2]
  push_cast
  ring

/-- The row reads no coefficient sum. -/
theorem rungsL2_shape (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    rungsL2 F d.shape h = rungsL2 F d h := by
  simp [rungsL2, listLen, NodeDatum.level_shape, NodeDatum.dim_shape]

theorem guardL2_shape (F : NodeFamily) (d : NodeDatum) : guardL2 F d.shape ↔ guardL2 F d := by
  exact and_congr Iff.rfl (and_congr (NodeDatum.parity_shape d) Iff.rfl)


/-! ### The net order of a mirror-symmetric class is even -/

theorem netC_mod_two {conf : Conf} {p : ℕ} {r M : ℤ} (hM : MirrorData conf p r M)
    (hpodd : (p : ℤ) % 2 = 1)
    (hcase : M = 2 * r - p ∨ (M = 2 * r ∧ conf.ord r % 2 = 0)) : conf.netC p r % 2 = 0 := by
  classical
  unfold Conf.netC
  have hsum : ∑ a ∈ conf.cls p r, ((conf.ord a : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => M - a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [hM.mirO a ha, ← two_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    · intro a ha hne hfix
      apply hne
      have hfix' : M - a = a := hfix
      rcases hcase with h | ⟨h, hord⟩
      · omega
      · have har : a = r := by omega
        rw [har]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    · intro a ha
      exact hM.mirP a ha
    · intro a ha
      simp
  have h2 : ((∑ a ∈ conf.cls p r, conf.ord a : ℤ) : ZMod 2) = 0 := by
    push_cast
    exact hsum
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2
  omega

/-! ### The integral facts of the shifted basis -/

section Facts

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma v_int_mul_ge {x y a b : ℤ} (hx : ((a : ℤ) : WithTop ℤ) ≤ v ((x : ℤ) : K))
    (hy : ((b : ℤ) : WithTop ℤ) ≤ v ((y : ℤ) : K)) :
    ((a + b : ℤ) : WithTop ℤ) ≤ v (((x * y : ℤ)) : K) := by
  rw [Int.cast_mul, AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add hx hy

lemma v_int_add_ge {x y : ℤ} {c : ℤ} (hx : ((c : ℤ) : WithTop ℤ) ≤ v ((x : ℤ) : K))
    (hy : ((c : ℤ) : WithTop ℤ) ≤ v ((y : ℤ) : K)) :
    ((c : ℤ) : WithTop ℤ) ≤ v (((x + y : ℤ)) : K) := by
  rw [Int.cast_add]
  exact v_add_ge hx hy

end Facts

/-- The total order of the reflected configuration is odd when the order at the centre is odd (the
other points come in pairs `±a` of equal order). -/
lemma ofFamilyRefl_total_odd (F : NodeFamily) (n : ℕ) (hc : Odd (F.centerOrder.getD 0)) :
    Odd (∑ b ∈ (Conf.ofFamilyRefl F n).pts, (Conf.ofFamilyRefl F n).ord b) := by
  classical
  have h0 : (0 : ℤ) ∈ (Conf.ofFamilyRefl F n).pts := by
    rw [Conf.mem_pts_ofFamilyRefl]
    right; right
    refine ⟨rfl, ?_⟩
    cases hcc : F.centerOrder with
    | none => simp [hcc] at hc
    | some c => simp
  rw [← Finset.add_sum_erase _ _ h0]
  have hord0 : (Conf.ofFamilyRefl F n).ord 0 = F.centerOrder.getD 0 := by simp [Conf.ofFamilyRefl]
  have hsum : ∑ a ∈ (Conf.ofFamilyRefl F n).pts.erase 0, (((Conf.ofFamilyRefl F n).ord a : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => -a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Conf.ofFamilyRefl_ord_neg, ← two_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    · intro a ha hne hfix
      apply hne
      have : a = 0 := by
        have hfix' : -a = a := hfix
        omega
      exact absurd this (Finset.ne_of_mem_erase ha)
    · intro a ha
      refine Finset.mem_erase.mpr ⟨by simpa using Finset.ne_of_mem_erase ha, ?_⟩
      have := Finset.mem_of_mem_erase ha
      rw [Conf.mem_pts_ofFamilyRefl] at this ⊢
      simp only [neg_neg, neg_eq_zero]
      tauto
    · intro a ha
      simp
  have h2 : ((∑ a ∈ (Conf.ofFamilyRefl F n).pts.erase 0, (Conf.ofFamilyRefl F n).ord a : ℤ) : ZMod 2) = 0 := by
    push_cast
    exact hsum
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2
  rw [hord0]
  obtain ⟨k, hk⟩ := hc
  obtain ⟨m, hm⟩ := this
  exact ⟨k + m, by push_cast at hm ⊢; omega⟩

/-- **Row L2 (C31), proved on the class form.**  Let `F` be a reflected node family at scale `n`, `p` a
prime and `r` the label of a generic y-class (`0 < r`, `2r < p`; the x-classes `±r` are in the bulk regime:
`Bulk`), with `v` restricted to `ℤ` the `p`-adic valuation, integral free constants `Ω`, and the
paper's hypotheses (RS) of [ADD] Prop A.1: `R` odd (odd total order), `z = 1` (twist none or `1`, no
character), a start `A₀ > 0`, segments `(lo, hi]` with `0 ≤ lo`, `0 ≤ hi` (the reflected setting).  If the
datum `δ(C) = F.datum n (p/n) (r/n)` satisfies the guard of L2 (the level counts at all positive
thresholds even, or all odd with even order at the label), then the
class matrix of the y-class (`F.reflMat`, the Gram matrix of `ℒ_r + ℒ_{−r}` on the powers of `y = x²`) has
the rung relation with the rungs `e + 1 + 4⌊i/2⌋`, `e = net order − J`: every `j × j` minor is `0` or has
valuation at least the sum of some `j` of the rungs. -/
theorem ur_L2 {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) {r : ℤ} (hr0 : 0 < r)
    (hr2 : 2 * r < p)
    (hgd : guardL2 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n))) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hpv : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) :
    RungRel v (rungsL2 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.reflMat n p r Ω h) := by
  obtain ⟨hF, hP, hχ', hunit, hcen⟩ := hgd
  have hχ : F.character = none := Option.isNone_iff_eq_none.mp hχ'
  have hodd := ofFamilyRefl_total_odd F n hcen
  have hp0 : 0 < p := hp.pos
  obtain ⟨M, hM, hMc⟩ := mirrorData_of_parity F hF hpos hn hp0 hr0 hr2 hP
  have hr' : ¬ (p : ℤ) ∣ 2 * r := by
    intro hd
    have := Int.le_of_dvd (by omega) hd
    omega
  have hp2 : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hpodd : (p : ℤ) % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · omega
    · omega
  have hc1 : ∀ k : ℤ, F.coefZ n K k = 1 := by
    intro k
    unfold NodeFamily.coefZ NodeFamily.coeffAt
    rcases hunit with h1 | h1 <;> simp [h1, hχ]
  have hint : ∀ m : ℤ, ((0 : ℤ) : WithTop ℤ) ≤ v ((m : ℤ) : K) := fun m => by
    simpa using hB.int m
  have hvp : ((1 : ℤ) : WithTop ℤ) ≤ v (((p : ℤ) : K)) := by
    have := hB.dvd (p : ℤ) 0 (by simp)
    simpa using this
  have hva : ∀ a ∈ (Conf.ofFamilyRefl F n).cls p r, ((1 : ℤ) : WithTop ℤ) ≤ v (((a - r : ℤ)) : K) := by
    intro a ha
    have := hB.dvd a r (Conf.mem_cls.mp ha).2
    simpa using this
  have hcase : M = 2 * r - p ∨ (M = 2 * r ∧ (Conf.ofFamilyRefl F n).ord r % 2 = 0) := by
    rcases hMc with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right
      refine ⟨h1, ?_⟩
      rw [Conf.ord_ofFamilyRefl_of_ne F n hr0.ne', abs_of_pos hr0]
      exact h2
  have hnet := netC_mod_two hM hpodd hcase
  have hpar : ((Conf.ofFamilyRefl F n).netC p r +
      ∑ b ∈ (Conf.ofFamilyRefl F n).pts, (Conf.ofFamilyRefl F n).ord b) % 2 = 1 := by
    have h1 := Int.odd_iff.mp hodd
    omega
  -- the base of the shifted basis and the setup
  have hsetup : ∃ β0 : ℤ, L2Setup v (Conf.ofFamilyRefl F n) Ω (F.coefZ n K) p r M (β0 : K) := by
    rcases hMc with h1 | ⟨h1, _⟩
    · refine ⟨r ^ 2 - r * p, hB, hB', hpv, hp2, hΩ, hc1, hM, hpar, ?_, ?_, ?_⟩
      · exact hB.int _
      · intro a ha
        have e : (a : K) ^ 2 - ((r ^ 2 - r * p : ℤ) : K) = (((a - r) * (a + r) + r * p : ℤ) : K) := by
          push_cast
          ring
        rw [e]
        have h2 : ((1 : ℤ) : WithTop ℤ) ≤ v ((((a - r) * (a + r) : ℤ)) : K) := by
          simpa using v_int_mul_ge (a := 1) (b := 0) (hva a ha) (hint (a + r))
        have h3 : ((1 : ℤ) : WithTop ℤ) ≤ v (((r * p : ℤ)) : K) := by
          simpa using v_int_mul_ge (a := 0) (b := 1) (hint r) hvp
        exact v_int_add_ge h2 h3
      · intro a ha
        have e : (a : K) ^ 2 + ((M - a : ℤ) : K) ^ 2 - 2 * ((r ^ 2 - r * p : ℤ) : K) =
            ((2 * (a - r) ^ 2 + p * (p + 2 * (a - r)) : ℤ) : K) := by
          rw [h1]
          push_cast
          ring
        rw [e]
        have hu := hva a ha
        have h2 : ((2 : ℤ) : WithTop ℤ) ≤ v (((2 * (a - r) ^ 2 : ℤ)) : K) := by
          have h4 : ((2 : ℤ) : WithTop ℤ) ≤ v ((((a - r) ^ 2 : ℤ)) : K) := by
            rw [sq]
            simpa using v_int_mul_ge hu hu
          simpa using v_int_mul_ge (a := 0) (b := 2) (hint 2) h4
        have h5 : ((1 : ℤ) : WithTop ℤ) ≤ v (((p + 2 * (a - r) : ℤ)) : K) := by
          refine v_int_add_ge hvp ?_
          simpa using v_int_mul_ge (a := 0) (b := 1) (hint 2) hu
        have h3 : ((2 : ℤ) : WithTop ℤ) ≤ v (((p * (p + 2 * (a - r)) : ℤ)) : K) := by
          simpa using v_int_mul_ge hvp h5
        exact v_int_add_ge h2 h3
    · refine ⟨r ^ 2, hB, hB', hpv, hp2, hΩ, hc1, hM, hpar, ?_, ?_, ?_⟩
      · exact hB.int _
      · intro a ha
        have e : (a : K) ^ 2 - ((r ^ 2 : ℤ) : K) = ((a - r) * (a + r) : ℤ) := by
          push_cast
          ring
        rw [e]
        simpa using v_int_mul_ge (a := 1) (b := 0) (hva a ha) (hint (a + r))
      · intro a ha
        have e : (a : K) ^ 2 + ((M - a : ℤ) : K) ^ 2 - 2 * ((r ^ 2 : ℤ) : K) =
            ((2 * (a - r) ^ 2 : ℤ) : K) := by
          rw [h1]
          push_cast
          ring
        rw [e]
        have hu := hva a ha
        have h4 : ((2 : ℤ) : WithTop ℤ) ≤ v ((((a - r) ^ 2 : ℤ)) : K) := by
          rw [sq]
          simpa using v_int_mul_ge hu hu
        simpa using v_int_mul_ge (a := 0) (b := 2) (hint 2) h4
  obtain ⟨β0, hS⟩ := hsetup
  -- the rungs
  have hJ : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).J = F.J := by
    simp [NodeFamily.datum, NodeFamily.datumAt]
  have hlev : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).level =
      (Conf.ofFamilyRefl F n).netC p r - F.J := by
    unfold NodeDatum.level
    rw [hJ, netC_ofFamilyRefl F hF hpos hn hp0 r hr']
  unfold rungsL2
  rw [hlev]
  refine rungRel_lin2 _ _ ?_
  have hrank := rank_le_dim_refl F hF hpos hn hp0 r hr'
  have hm : min h (∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a) ≤
      listLen F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h := by
    unfold listLen
    split_ifs with ht
    · omega
    · omega
  exact refl_L2_minorRel (J := F.J) hS h _ hm

end CatalanCore.Uniform.Content.Generic.UR
