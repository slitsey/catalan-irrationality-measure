module

public import CatalanCore.Uniform.Content.Generic.UR.Rungs
public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm
public import CatalanCore.Uniform.Content.Generic.UR.RowL4Frame

@[expose] public section

/-!
# Row L4 (row C19): twisted one-sided simple-pole class, the forced block of rungs `0`

Schema §3 (R2), row L4 ([EXC] Lemma F, [DN] Theorem DN, DN_J; T24dnj Theorems `1_J` and `V_J`; T23et).
The family has a twist, is one-sided, has no start, simple poles, and the pole coset is `0` or there are
no zero nodes (`BlockRule`).  A class with ordered node orders `o_k` (`orderList`) has `M = −Σ o_k`,
`ℓ = #{late poles} = #{o_k < 0} − [first node is an early pole]` and the block `(ℓ, M − 2ℓ + J + 1)`
whenever that length is `≥ 2`: the rungs `ℓ ≤ i < ℓ + (M − 2ℓ + J + 1)` are `0` (T24dnj: for every
`J ≥ 0`, `r ≥ 2`, `p ∉ E(t, z₀)`; the sign correction `(−1)^{J+1}` of Theorem `1_J` does not change the
vanishing of `Φ`).  The generic rungs `e + 2i` surround the block.  The block is not used at a root of
`Φ_b^{(J)}(z₀) = Σ_{i<b} z₀^i (θ + i)^{−(J+1)}` for a candidate end `b ≥ 2` of a late pole
(EXC-BLOCK: the class is then read by row L1, a lower bound).  `ExcHit` is that test.

Exceptional twist (T23et, (W1)): an isolated zero of `D_{n+1}(t; z₀)` (`D_n`, `D_{n+2}` nonzero, the
indices `n, n + 1` outside the block) replaces the rungs `e + 2n, e + 2n + 2` by the double rung
`e + 2n + 1` (`riseAt`, `rowL4Rise`); the closed counts are the `dN`, `dS` of (X8).

Frame A (`ur_L4A`): the class form of a simple-pole class is a point-mass form; Heine (`RowL4Heine`) gives the
frame-A list, which dominates the block list (`MinorRel.of_inj`).  The early pole is `NodeDatum.early`: a
pole in the first period whose net order at the base point is negative.

Read from `δ(C)`: `orderList` (through `late`, `netOrder`), `firstPole`, `baseOrder`, `J`, `wins` (net order);
from the family: `twist` (value `z₀`), `reflection`, `start`, the pole profile, `coset` (`θ = c'`) and the
segment orders.  No coefficient sum (`rungsL4_shape`).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic

/-! ### The guard -/

/-- `Φ_b^{(J)}(z) = Σ_{i<b} z^i / (θ + i)^{J+1}`. -/
def Phi (J : ℕ) (z θ : ℚ) (b : ℕ) : ℚ := ∑ i ∈ Finset.range b, z ^ i / (θ + (i : ℚ)) ^ (J + 1)

/-- The offset `θ` of the pole lattice: `c' − ⌈c'⌉ + 1` if the nearest node is an early pole, else `1`. -/
noncomputable def thetaOf (F : NodeFamily) (mu1 : Bool) : ℚ :=
  if mu1 then F.cp - (⌈F.cp⌉ : ℚ) + 1 else 1

/-- **The first node of the class is an early pole**: a pole in the first period (`firstPole`) whose net order
at the base point is negative (a pole cancelled by a zero is no pole). -/
def NodeDatum.early (d : NodeDatum) : Bool := d.firstPole && decide (d.baseOrder < 0)

/-- **EXC-BLOCK test**: some late pole node `k` of the ordered node orders `o` has a candidate end
`b ≥ 2` (`b = k`, and also `k + 1` unless the first node is an early pole) at a root of `Φ_b^{(J)}(z)`. -/
def ExcHit (J : ℕ) (z θ : ℚ) (mu1 : Bool) (o : List ℤ) : Prop :=
  ∃ k : ℕ, k < o.length ∧ o.getD k 0 < 0 ∧ ¬(mu1 = true ∧ k = 0) ∧
    ∃ b : ℕ, b ∈ (if mu1 then [k] else [k, k + 1]) ∧ 2 ≤ b ∧ Phi J z θ b = 0

/-- The number `ℓ` of late poles of the class: the pole nodes minus the early first node. -/
def NodeDatum.late (d : NodeDatum) : ℕ :=
  (d.orderList.filter fun o => decide (o < 0)).length - (if d.early then 1 else 0)

/-- The block length `M − 2ℓ + J + 1`, `M = −(net order)`. -/
def NodeDatum.blockLen (d : NodeDatum) : ℤ := -d.netOrder - 2 * (d.late : ℤ) + d.J + 1

/-- The applicability of the forced-block rule (twisted, one-sided, no start, simple poles, pole coset
`0` or no zero node). -/
def NodeFamily.BlockRule (F : NodeFamily) : Prop :=
  F.twist.isSome = true ∧ F.reflection = false ∧ F.start = none ∧ (∀ y, F.pprof y ≤ 1) ∧
    (F.coset = 0 ∨ ∀ s ∈ F.segments, s.order ≤ 0)

/-- The guard of L4: the rule applies, the block has length `≥ 2`, and (for a numeric twist `z₀`) no
candidate end is a root of `Φ`. -/
def guardL4 (F : NodeFamily) (d : NodeDatum) : Prop :=
  F.BlockRule ∧ 2 ≤ d.blockLen ∧
    ∀ z : ℚ, F.twist.bind Coef.val? = some z →
      ¬ExcHit d.J z (thetaOf F d.early) d.early d.orderList

/-- At a root of `Φ` the guard fails (EXC-BLOCK): the block is not used. -/
theorem not_guardL4_of_excHit (F : NodeFamily) (d : NodeDatum) (z : ℚ)
    (hz : F.twist.bind Coef.val? = some z)
    (hx : ExcHit d.J z (thetaOf F d.early) d.early d.orderList) : ¬guardL4 F d :=
  fun hg => hg.2.2 z hz hx

/-! ### The rung list -/

/-- The block pattern: `0` on `p ≤ i < p + L`, `e + 2i` elsewhere. -/
def pat (e : ℤ) (p L : ℕ) (i : ℕ) : ℤ := if p ≤ i ∧ i < p + L then 0 else e + 2 * (i : ℤ)

/-- Row L4: the generic rungs `e + 2i` for `i < ℓ`, then `L = M − 2ℓ + J + 1` zeros, then the generic
rungs `e + 2i` for `ℓ + L ≤ i < h + L`. -/
def rungsL4 (F : NodeFamily) (d : NodeDatum) (h : ℕ) : List ℤ :=
  lin d.level d.late ++ List.replicate d.blockLen.toNat 0
    ++ lin (d.level + 2 * ((d.late + d.blockLen.toNat : ℕ) : ℤ)) (h - d.late)

/-- Row L4 of the local table. -/
def rowL4 : LocalRow := { guard := guardL4, rungs := rungsL4 }

/-- **The block rung is `0`**: the slope `e + 2ℓ + L − 1` of the Newton polygon over the block ([SG] Thm N,
the paper's `bv`) vanishes when `L = M − 2ℓ + J + 1`. -/
theorem blockRung_zero (d : NodeDatum) (hL : 2 ≤ d.blockLen) :
    d.level + 2 * (d.late : ℤ) + (d.blockLen.toNat : ℤ) - 1 = 0 := by
  have h1 : (d.blockLen.toNat : ℤ) = d.blockLen := Int.toNat_of_nonneg (by omega)
  rw [h1]
  unfold NodeDatum.level NodeDatum.blockLen
  ring

theorem rungsL4_length (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (rungsL4 F d h).length = d.late + d.blockLen.toNat + (h - d.late) := by
  simp [rungsL4, lin, Nat.add_assoc]

/-- **The list is the paper's pattern** (`0` on the block, `e + 2i` elsewhere, `h + L` entries) once
`ℓ ≤ h`. -/
theorem ariL_add (a : ℕ → ℤ) (p q : ℕ) :
    ariL a (p + q) = ariL a p ++ ariL (fun i => a (p + i)) q := by
  simp [ariL, List.range_add, List.map_map, Function.comp_def]

theorem rungsL4_eq_pattern (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hℓ : d.late ≤ h) :
    rungsL4 F d h = ariL (pat d.level d.late d.blockLen.toNat) (h + d.blockLen.toNat) := by
  have hsplit : h + d.blockLen.toNat = (d.late + d.blockLen.toNat) + (h - d.late) := by omega
  rw [hsplit, ariL_add, ariL_add]
  unfold rungsL4
  congr 2
  · unfold lin ariL
    apply List.map_congr_left
    intro i hi
    have hi' : i < d.late := List.mem_range.mp hi
    simp only [pat]
    rw [if_neg (by omega)]
  · have h0 : ariL (fun i => pat d.level d.late d.blockLen.toNat (d.late + i)) d.blockLen.toNat
        = ariL (fun _ => (0 : ℤ)) d.blockLen.toNat := by
      unfold ariL
      apply List.map_congr_left
      intro i hi
      have hi' : i < d.blockLen.toNat := List.mem_range.mp hi
      simp only [pat]
      rw [if_pos (by omega)]
    rw [h0]
    simp [ariL]
  · unfold lin ariL
    apply List.map_congr_left
    intro i hi
    simp only [pat]
    rw [if_neg (by omega)]
    push_cast
    ring

/-- **Closed count**: the three pieces. -/
theorem rungsL4_rcnt (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rcnt (rungsL4 F d h) v
      = min d.late ((v - d.level) / 2 + 1).toNat + (if 0 ≤ v then d.blockLen.toNat else 0)
        + min (h - d.late)
          ((v - (d.level + 2 * ((d.late + d.blockLen.toNat : ℕ) : ℤ))) / 2 + 1).toNat := by
  unfold rungsL4
  rw [rcnt_append, rcnt_append, rcnt_lin, rcnt_replicate_zero, rcnt_lin]

/-- The closed sum of the first `min(m, K)` rungs of `lin e m` at `v`. -/
def sumLin (e : ℤ) (m : ℕ) (v : ℤ) : ℤ :=
  (min m ((v - e) / 2 + 1).toNat : ℕ) * e
    + (min m ((v - e) / 2 + 1).toNat : ℕ) * ((min m ((v - e) / 2 + 1).toNat : ℕ) - 1 : ℤ)

/-- **Closed sum**: the zeros of the block contribute nothing. -/
theorem rungsL4_rsum (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rsum (rungsL4 F d h) v
      = sumLin d.level d.late v
        + sumLin (d.level + 2 * ((d.late + d.blockLen.toNat : ℕ) : ℤ)) (h - d.late) v := by
  unfold rungsL4
  rw [rsum_append, rsum_append, rsum_lin, rsum_replicate_zero, rsum_lin, add_zero]
  rfl

/-- The row reads no coefficient sum. -/
theorem orderList_shape (d : NodeDatum) : d.shape.orderList = d.orderList := by
  simp [NodeDatum.shape, NodeDatum.orderList, Function.comp_def, Win.shape, List.flatMap_map]

theorem late_shape (d : NodeDatum) : d.shape.late = d.late := by
  have h1 : d.shape.early = d.early := rfl
  unfold NodeDatum.late
  rw [orderList_shape, h1]

theorem blockLen_shape (d : NodeDatum) : d.shape.blockLen = d.blockLen := by
  have h2 : d.shape.J = d.J := rfl
  unfold NodeDatum.blockLen
  rw [NodeDatum.netOrder_shape, late_shape, h2]

theorem rungsL4_shape (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    rungsL4 F d.shape h = rungsL4 F d h := by
  unfold rungsL4
  rw [NodeDatum.level_shape, late_shape, blockLen_shape]

theorem guardL4_shape (F : NodeFamily) (d : NodeDatum) : guardL4 F d.shape ↔ guardL4 F d := by
  unfold guardL4
  rw [blockLen_shape, orderList_shape]
  exact Iff.rfl

/-! ### The family-level link of frame A (spec §3.4, A9) -/

section Link

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma profile_ge_neg_one (F : NodeFamily) (h1 : ∀ y, F.pprof y ≤ 1) (y : ℚ) : -1 ≤ F.profile y := by
  have h2 := F.zprof_nonneg y
  have h3 := h1 y
  unfold NodeFamily.profile
  omega

lemma ratx_pos {n p : ℕ} (hn : 0 < n) (hp : 0 < p) : (0 : ℚ) < (p : ℚ) / n :=
  div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)

/-- The label of the class `r mod p` at the modulus `p/n` is `(r mod p)/n`. -/
lemma rep1_cast_div {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) :
    rep1 ((p : ℚ) / n) ((r : ℚ) / n) = ((r % (p : ℤ) : ℤ) : ℚ) / n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold rep1
  have h1 : ((r : ℚ) / n) / ((p : ℚ) / n) = (r : ℚ) / (p : ℚ) := by field_simp
  rw [h1, Rat.floor_intCast_div_natCast]
  have h2 : ((r % (p : ℤ) : ℤ) : ℚ) = (r : ℚ) - (p : ℚ) * ((r / (p : ℤ) : ℤ) : ℚ) := by
    rw [Int.emod_def]; push_cast; ring
  rw [h2]
  ring

lemma datum_eq_datumAt (F : NodeFamily) (hF : F.reflection = false) (n : ℕ) (x β : ℚ) :
    F.datum n x β = F.datumAt n x (rep1 x β) := by
  simp [NodeFamily.datum, rep, hF]

lemma datum_orderList (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) :
    (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).orderList =
      ((F.classNodes (ratx_pos hn hp) (rep1 ((p : ℚ) / n) ((r : ℚ) / n))).sort (· ≤ ·)).map
        F.profile := by
  rw [datum_eq_datumAt F hF, NodeFamily.orderList_datumAt F (ratx_pos hn hp)]

lemma datum_orderList_ge (F : NodeFamily) (hF : F.reflection = false) (h1 : ∀ y, F.pprof y ≤ 1)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) :
    ∀ o ∈ (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).orderList, -1 ≤ o := by
  intro o ho
  rw [datum_orderList F hF hn hp r] at ho
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp ho
  exact profile_ge_neg_one F h1 y

lemma sum_ge_neg_count (l : List ℤ) (h : ∀ o ∈ l, -1 ≤ o) :
    -(((l.filter fun o => decide (o < 0)).length : ℕ) : ℤ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons o t ih =>
    have ho := h o (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    by_cases hneg : o < 0
    · simp [List.filter_cons, hneg]
      omega
    · simp [List.filter_cons, hneg]
      omega

lemma list_neg_count_map (l : List ℚ) (f : ℚ → ℤ) :
    ((l.map f).filter fun o => decide (o < 0)).length =
      (l.map fun y => if f y < 0 then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons y t ih =>
    by_cases hy : f y < 0
    · simp [List.filter_cons, hy, ih, add_comm]
    · simp [List.filter_cons, hy, ih]

/-- **The pole count**: the simple poles of the class are the pole nodes of the datum. -/
lemma simplePoles_card (F : NodeFamily) (hF : F.reflection = false) (h1 : ∀ y, F.pprof y ≤ 1)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) :
    ((Conf.ofFamily F n).simplePoles p (-r)).card =
      ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).orderList.filter fun o => decide (o < 0)).length := by
  classical
  rw [datum_orderList F hF hn hp r, list_neg_count_map]
  have hsum : (((F.classNodes (ratx_pos hn hp) (rep1 ((p : ℚ) / n) ((r : ℚ) / n))).sort (· ≤ ·)).map
      (fun y => if F.profile y < 0 then 1 else 0)).sum =
      ∑ y ∈ F.classNodes (ratx_pos hn hp) (rep1 ((p : ℚ) / n) ((r : ℚ) / n)),
        (if F.profile y < 0 then 1 else 0 : ℕ) := by
    rw [(List.Perm.map _ (Finset.sort_perm_toList _ (· ≤ ·))).sum_eq, Finset.sum_map_toList]
  rw [hsum]
  have key := sum_class_ofFamilyPos F hF hn hp r (fun y => if F.profile y < 0 then (1 : ℤ) else 0)
    (fun y hy => by simp [profile_eq_zero_of_notMem F hy])
  have hsp : (Conf.ofFamily F n).simplePoles p (-r) =
      (((Conf.ofFamilyPos F n).cls p r).filter fun j : ℤ => F.profile ((j : ℚ) / n) < 0).map
        (Equiv.neg ℤ).toEmbedding := by
    unfold Conf.simplePoles Conf.ofFamily
    rw [Conf.cls_neg, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    have e : (Conf.neg (Conf.ofFamilyPos F n)).ord (-j) = F.profile ((j : ℚ) / n) := by
      simp [Conf.neg, Conf.ofFamilyPos]
    have g := profile_ge_neg_one F h1 ((j : ℚ) / n)
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.neg_apply]
    rw [e]
    omega
  rw [hsp, Finset.card_map, Finset.card_filter]
  have : (((∑ j ∈ (Conf.ofFamilyPos F n).cls p r, (if F.profile ((j : ℚ) / n) < 0 then 1 else 0 : ℕ) : ℕ)) : ℤ)
      = (((∑ y ∈ F.classNodes (ratx_pos hn hp) (rep1 ((p : ℚ) / n) ((r : ℚ) / n)),
        (if F.profile y < 0 then 1 else 0 : ℕ) : ℕ)) : ℤ) := by
    push_cast
    exact key
  exact_mod_cast this

lemma netOrder_ge (F : NodeFamily) (hF : F.reflection = false) (h1 : ∀ y, F.pprof y ≤ 1)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) :
    -((((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).orderList.filter fun o => decide (o < 0)).length : ℕ) : ℤ)
      ≤ (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder := by
  rw [NodeDatum.netOrder_eq_sum]
  exact sum_ge_neg_count _ (datum_orderList_ge F hF h1 hn hp r)

/-- **The early pole is a pole of the configuration inside the first period**: it is the class point
`−(r mod p)`, of window `< p`. -/
lemma early_pole (F : NodeFamily) (hF : F.reflection = false) (hst : F.start = none)
    (h1 : ∀ y, F.pprof y ≤ 1) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (he : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).early = true) :
    (-(r % (p : ℤ)) ∈ (Conf.ofFamily F n).cls p (-r)) ∧ (Conf.ofFamily F n).ord (-(r % (p : ℤ))) = -1 ∧
      (Conf.ofFamily F n).win (-(r % (p : ℤ))) < p := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℤ, j0 = r % (p : ℤ) := ⟨_, rfl⟩
  have hp' : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hj0lo : 0 ≤ j0 := by rw [hj0]; exact Int.emod_nonneg r hp'.ne'
  have hj0hi : j0 < (p : ℤ) := by rw [hj0]; exact Int.emod_lt_of_pos r hp'
  rw [← hj0]
  have hbase : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).baseOrder = F.profile ((j0 : ℚ) / n) := by
    rw [datum_eq_datumAt F hF, rep1_cast_div hn hp r, ← hj0]
    rfl
  have hneg : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).baseOrder < 0 := by
    unfold NodeDatum.early at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.2
  rw [hbase] at hneg
  have hge := profile_ge_neg_one F h1 ((j0 : ℚ) / n)
  have hpts : -j0 ∈ (Conf.ofFamily F n).pts := by
    rw [Conf.ofFamily, Conf.mem_neg_pts, neg_neg, Conf.mem_pts_ofFamilyPos F hn]
    by_contra hns
    have := profile_eq_zero_of_notMem F hns
    omega
  have hmod : (-j0) % (p : ℤ) = (-r) % (p : ℤ) := by
    have e : -j0 = -r + (p : ℤ) * (r / (p : ℤ)) := by
      have := Int.emod_def r (p : ℤ)
      rw [← hj0] at this
      linarith
    rw [e, Int.add_mul_emod_self_left]
  have hord : (Conf.ofFamily F n).ord (-j0) = F.profile ((j0 : ℚ) / n) := by
    simp [Conf.ofFamily, Conf.neg, Conf.ofFamilyPos]
  have hk0 : F.k0 n = 0 := by simp [NodeFamily.k0, hst]
  refine ⟨Conf.mem_cls.mpr ⟨hpts, hmod⟩, by rw [hord]; omega, ?_⟩
  have hw : (Conf.ofFamily F n).win (-j0) = (F.k0 n - 1 + j0).toNat := by
    simp [Conf.ofFamily, Conf.neg, Conf.ofFamilyPos]
  rw [hw, hk0]
  omega

/-- The entries of the block list below the late poles are the generic rungs. -/
lemma rungsL4_get_lt (F : NodeFamily) (d : NodeDatum) (h : ℕ) (i : ℕ) (hi : i < d.late)
    (hlen : i < (rungsL4 F d h).length) : (rungsL4 F d h)[i] = d.level + 2 * (i : ℤ) := by
  unfold rungsL4
  simp [List.getElem_append, lin, ariL, hi, show i < d.late + d.blockLen.toNat by omega]

/-- The first entry of the block is `0`. -/
lemma rungsL4_get_late (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hbl : 1 ≤ d.blockLen)
    (hlen : d.late < (rungsL4 F d h).length) : (rungsL4 F d h)[d.late] = 0 := by
  unfold rungsL4
  have hb : 0 < d.blockLen.toNat := by omega
  simp [List.getElem_append, lin, ariL, hb, show d.blockLen.toNat ≠ 0 by omega]

lemma rungsL4_get_block (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hbl : 1 ≤ d.blockLen) (i : ℕ)
    (hi : i = d.late) (hlen : i < (rungsL4 F d h).length) : (rungsL4 F d h)[i] = 0 := by
  subst hi
  exact rungsL4_get_late F d h hbl hlen

/-- **Row L4 (C19), frame A, at the paper's rungs.**  A one-sided, start-free family of simple poles
(`pprof ≤ 1`), a class in the bulk with integral constants and coefficients, and a block of length `≥ 1`
at the class datum.  Then the class matrix of the construction form read in frame A (the residue form,
exact in `K[X]`) satisfies the rung relation with the block list `rungsL4`: `e + 2i` below the late
poles, the zeros of the block, `e + 2i` above.  The class form is a point-mass form
`Σ ω_a ev_a` (`frameA_minorRel`); Heine's lemma gives `(e + 2i)_{i<ℓ}`, `(e + J + 1 + 2i)`, and the
block list is dominated by it (`MinorRel.of_inj`): with an early pole the frame-A rung `ℓ` is `ℓ + Z ≥ 0`
(`Z` the net order of the non-pole nodes), without one the rank is `ℓ`.  The roots of `Φ` are not needed
here: they matter only for frame B (the class form of the pooled twisted roots). -/
theorem ur_L4A_aux (F : NodeFamily) (hF : F.reflection = false) (hst : F.start = none)
    (hpp : ∀ y, F.pprof y ≤ 1) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hv : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k))
    (hbl : 1 ≤ (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).blockLen) :
    RungRel v (rungsL4 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.classMatΩ n p r Ω h) := by
  classical
  set d := F.datum n ((p : ℚ) / n) ((r : ℚ) / n) with hd
  have hJ : d.J = F.J := by simp [hd, NodeFamily.datum, NodeFamily.datumAt]
  set conf := Conf.ofFamily F n with hconf
  have hs : ∀ a ∈ conf.cls p (-r), -1 ≤ conf.ord a := fun a _ => by
    have : conf.ord a = F.profile (((-a : ℤ) : ℚ) / n) := by
      simp [hconf, Conf.ofFamily, Conf.neg, Conf.ofFamilyPos]
    rw [this]
    exact profile_ge_neg_one F hpp _
  have hP : (conf.simplePoles p (-r)).card =
      (d.orderList.filter fun o => decide (o < 0)).length := simplePoles_card F hF hpp hn hp r
  have hNO : -(((d.orderList.filter fun o => decide (o < 0)).length : ℕ) : ℤ) ≤ d.netOrder :=
    netOrder_ge F hF hpp hn hp r
  have hnet : conf.netC p (-r) = d.netOrder := netC_ofFamily F hF hn hp r
  let E : Finset ℤ := if d.early = true then {-(r % (p : ℤ))} else ∅
  have hE : ∀ a ∈ E, a ∈ conf.cls p (-r) ∧ conf.ord a = -1 ∧ conf.win a < p := by
    intro a ha
    by_cases he : d.early = true
    · have ha' : a = -(r % (p : ℤ)) := by simpa [E, he] using ha
      rw [ha']
      exact early_pole F hF hst hpp hn hp r he
    · simp [E, he] at ha
  have hEcard : E.card = if d.early = true then 1 else 0 := by
    by_cases he : d.early = true <;> simp [E, he]
  have hEsub : E ⊆ conf.simplePoles p (-r) := fun a ha => by
    obtain ⟨h1, h2, _⟩ := hE a ha
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := conf.simplePoles p (-r))
    (fun a => a ∉ E)
  have hEeq : (conf.simplePoles p (-r)).filter (fun a => ¬ a ∉ E) = E := by
    ext a
    simp only [Finset.mem_filter, not_not]
    exact ⟨fun h => h.2, fun h => ⟨hEsub h, h⟩⟩
  rw [hEeq] at hsplit
  have hlate : d.late + (if d.early = true then 1 else 0) =
      (d.orderList.filter fun o => decide (o < 0)).length := by
    have hEle := Finset.card_le_card hEsub
    unfold NodeDatum.late
    by_cases he : d.early = true
    · simp only [he, if_true] at hEcard ⊢
      omega
    · simp only [he, if_false] at hEcard ⊢
      omega
  have hℓ : ((conf.simplePoles p (-r)).filter fun a => a ∉ E).card = d.late := by
    omega
  have key := frameA_minorRel (J := F.J) (Ω := Ω) (c := F.coefZ n K) h hB hΩ hc hv hs E hE d.late
    (if d.early = true then 1 else 0) hℓ hEcard
  have key' : MinorRel v (fun i : Fin (d.late + (if d.early = true then 1 else 0)) =>
      (if (i : ℕ) < d.late then conf.netC p (-r) - F.J
        else (conf.netC p (-r) - F.J) + (F.J : ℤ) + 1) + 2 * ((i : ℕ) : ℤ))
      (F.classMatΩ n p r Ω h) := key
  have hlen := rungsL4_length F d h
  have hε1 : (if d.early = true then 1 else 0) ≤ d.blockLen.toNat := by
    split_ifs <;> omega
  unfold RungRel
  refine MinorRel.of_inj (fun i : Fin (d.late + (if d.early = true then 1 else 0)) =>
    (⟨(i : ℕ), by have := i.2; omega⟩ : Fin (rungsL4 F d h).length)) ?_ ?_ key'
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro i
    have hi := i.2
    by_cases hlt : (i : ℕ) < d.late
    · simp only [List.get_eq_getElem, hlt, ↓reduceIte]
      rw [rungsL4_get_lt F d h i hlt (by omega)]
      unfold NodeDatum.level
      rw [hnet, hJ]
    · have hε : (if d.early = true then 1 else 0) = 1 := by
        split_ifs at hi ⊢ <;> omega
      have hieq : (i : ℕ) = d.late := by omega
      simp only [List.get_eq_getElem, hlt, ↓reduceIte]
      rw [rungsL4_get_block F d h hbl (i : ℕ) hieq (by omega), hnet]
      omega

/-- **Row L4 (C19), frame A, under the row's guard.**  The only hypothesis on the family is the guard
`guardL4` (`BlockRule`: twisted, one-sided, no start, simple poles; block length `≥ 2`; no root of `Φ`),
the paper's own case split.  Classes of a family outside `BlockRule` (a start, higher pole orders,
reflection) are read by rows L1, L3, L5, which are lower bounds valid there. -/
theorem ur_L4A (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hv : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k))
    (hg : guardL4 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n))) :
    RungRel v (rungsL4 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.classMatΩ n p r Ω h) :=
  ur_L4A_aux F hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2.1 hn hp r Ω h hB hv hΩ hc (by have := hg.2.1; omega)

end Link


/-! ### The exceptional twist: the rise at an isolated zero of `D_{n+1}(t; z₀)` -/

/-- The pair shift at the indices `n, n + 1` of a list whose entries there are `a, a + 2`: they become
`a + 1, a + 1` (T23et (W1): `r_i = e + 2i + [i = n] − [i = n + 1]`). -/
def riseAt (l : List ℤ) (n : ℕ) (a : ℤ) : List ℤ := l.take n ++ [a + 1, a + 1] ++ l.drop (n + 2)

theorem split_two (l : List ℤ) (n : ℕ) (hn : n + 1 < l.length) (a : ℤ) (ha : l[n]'(by omega) = a)
    (hb : l[n + 1] = a + 2) : l = l.take n ++ [a, a + 2] ++ l.drop (n + 2) := by
  have h1 : l.drop n = l[n]'(by omega) :: l[n + 1] :: l.drop (n + 2) := by
    rw [List.drop_eq_getElem_cons (by omega : n < l.length),
      List.drop_eq_getElem_cons (by omega : n + 1 < l.length)]
  conv_lhs => rw [← List.take_append_drop n l, h1]
  rw [ha, hb]
  simp

lemma rcnt_pair (a b v : ℤ) :
    rcnt [a, b] v = (if a ≤ v then 1 else 0) + (if b ≤ v then 1 else 0) := by
  show rcnt ([a] ++ [b]) v = _
  rw [rcnt_append, rcnt_singleton, rcnt_singleton]

lemma rsum_pair (a b v : ℤ) :
    rsum [a, b] v = (if a ≤ v then a else 0) + (if b ≤ v then b else 0) := by
  show rsum ([a] ++ [b]) v = _
  rw [rsum_append, rsum_singleton, rsum_singleton]

/-- **The rise in counts** ((X8): `dN = 2[v ≥ a + 1] − [v ≥ a] − [v ≥ a + 2]`). -/
theorem riseAt_rcnt (l : List ℤ) (n : ℕ) (hn : n + 1 < l.length) (a : ℤ) (ha : l[n]'(by omega) = a)
    (hb : l[n + 1] = a + 2) (v : ℤ) :
    rcnt (riseAt l n a) v + (if a ≤ v then 1 else 0) + (if a + 2 ≤ v then 1 else 0)
      = rcnt l v + 2 * (if a + 1 ≤ v then 1 else 0) := by
  have e := split_two l n hn a ha hb
  unfold riseAt
  conv_rhs => rw [e]
  rw [rcnt_append, rcnt_append, rcnt_append, rcnt_append, rcnt_pair, rcnt_pair]
  split_ifs <;> omega

/-- **The rise in sums** ((X8): `dS`). -/
theorem riseAt_rsum (l : List ℤ) (n : ℕ) (hn : n + 1 < l.length) (a : ℤ) (ha : l[n]'(by omega) = a)
    (hb : l[n + 1] = a + 2) (v : ℤ) :
    rsum (riseAt l n a) v + (if a ≤ v then a else 0) + (if a + 2 ≤ v then a + 2 else 0)
      = rsum l v + 2 * (if a + 1 ≤ v then a + 1 else 0) := by
  have e := split_two l n hn a ha hb
  unfold riseAt
  conv_rhs => rw [e]
  rw [rsum_append, rsum_append, rsum_append, rsum_append, rsum_pair, rsum_pair]
  split_ifs <;> omega

/-- An isolated zero of the type determinants `D_k`: `D_{n+1} = 0`, `D_n ≠ 0`, `D_{n+2} ≠ 0`. -/
def Isolated (D : ℕ → ℚ) (n : ℕ) : Prop := D (n + 1) = 0 ∧ D n ≠ 0 ∧ D (n + 2) ≠ 0

/-- The entries of the block list outside the block are the generic rungs. -/
theorem rungsL4_entries (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hℓ : d.late ≤ h) (n : ℕ)
    (hout : n + 1 < d.late ∨ d.late + d.blockLen.toNat ≤ n) (hlen : n + 1 < h + d.blockLen.toNat) :
    (rungsL4 F d h)[n]'(by rw [rungsL4_eq_pattern F d h hℓ]; simp; omega) = d.level + 2 * (n : ℤ) ∧
      (rungsL4 F d h)[n + 1]'(by rw [rungsL4_eq_pattern F d h hℓ]; simp; omega)
        = d.level + 2 * (n : ℤ) + 2 := by
  constructor
  · simp only [rungsL4_eq_pattern F d h hℓ, getElem_ariL, pat]
    rw [if_neg (by omega)]
  · simp only [rungsL4_eq_pattern F d h hℓ, getElem_ariL, pat]
    rw [if_neg (by omega)]
    push_cast
    ring

/-- The exceptional-twist list: the block list with the rung pair `(e + 2n, e + 2n + 2)` replaced
by `(e + 2n + 1, e + 2n + 1)`. -/
def rungsL4Rise (F : NodeFamily) (d : NodeDatum) (h n : ℕ) : List ℤ :=
  riseAt (rungsL4 F d h) n (d.level + 2 * (n : ℤ))

/-- **Row L4, exceptional-twist branch (T23et).**  `D` is the closed type determinant `D_k(t; z₀)`
of the class type, `n` its isolated zero index.  The guard is the block guard, the isolated zero, and
the indices `n, n + 1` outside the block. -/
def rowL4Rise (D : NodeFamily → NodeDatum → ℕ → ℚ) (n : NodeFamily → NodeDatum → ℕ) : LocalRow where
  guard F d := guardL4 F d ∧ Isolated (D F d) (n F d) ∧
    (n F d + 1 < d.late ∨ d.late + d.blockLen.toNat ≤ n F d)
  rungs F d h := rungsL4Rise F d h (n F d)

/-- The rise in counts for the row list. -/
theorem rungsL4Rise_rcnt (F : NodeFamily) (d : NodeDatum) (h n : ℕ) (hℓ : d.late ≤ h)
    (hout : n + 1 < d.late ∨ d.late + d.blockLen.toNat ≤ n) (hlen : n + 1 < h + d.blockLen.toNat)
    (v : ℤ) :
    rcnt (rungsL4Rise F d h n) v + (if d.level + 2 * (n : ℤ) ≤ v then 1 else 0)
        + (if d.level + 2 * (n : ℤ) + 2 ≤ v then 1 else 0)
      = rcnt (rungsL4 F d h) v + 2 * (if d.level + 2 * (n : ℤ) + 1 ≤ v then 1 else 0) := by
  obtain ⟨h1, h2⟩ := rungsL4_entries F d h hℓ n hout hlen
  have hn : n + 1 < (rungsL4 F d h).length := by
    rw [rungsL4_length]; omega
  exact riseAt_rcnt _ n hn _ h1 h2 v

/-- The rise in sums for the row list. -/
theorem rungsL4Rise_rsum (F : NodeFamily) (d : NodeDatum) (h n : ℕ) (hℓ : d.late ≤ h)
    (hout : n + 1 < d.late ∨ d.late + d.blockLen.toNat ≤ n) (hlen : n + 1 < h + d.blockLen.toNat)
    (v : ℤ) :
    rsum (rungsL4Rise F d h n) v + (if d.level + 2 * (n : ℤ) ≤ v then d.level + 2 * (n : ℤ) else 0)
        + (if d.level + 2 * (n : ℤ) + 2 ≤ v then d.level + 2 * (n : ℤ) + 2 else 0)
      = rsum (rungsL4 F d h) v
        + 2 * (if d.level + 2 * (n : ℤ) + 1 ≤ v then d.level + 2 * (n : ℤ) + 1 else 0) := by
  obtain ⟨h1, h2⟩ := rungsL4_entries F d h hℓ n hout hlen
  have hn : n + 1 < (rungsL4 F d h).length := by
    rw [rungsL4_length]; omega
  exact riseAt_rsum _ n hn _ h1 h2 v


end CatalanCore.Uniform.Content.Generic.UR
