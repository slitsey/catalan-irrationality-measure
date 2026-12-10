module

public import CatalanCore.Uniform.Content.Generic.UR.Rungs
public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm
public import CatalanCore.Uniform.Content.Generic.UR.FamilyRank
public import CatalanCore.Uniform.Content.Generic.UR.RowL3Conf

@[expose] public section

/-!
# Row L3 (row C32): started sum, one pole node, rungs `0` from the cap index

Schema §3 (R2), row L3 ([F1] Props 3.2, 3.3, audit repairs A4, A5): the family has a start `A₀`, the class has
exactly one pole node `y₀`, and the class is not dead.  The rungs are the first `cap` rungs `e + 2i` of the
base list followed by zeros, with

  `cap = min(L, Σ_{ξ = a + i, p ∣ i, 1 ≤ i ≤ win a} (J + 1 − o_ξ)₊)`,

`a = −y₀ n` the pole of the class of `Conf.ofFamily F n`, `L` its net pole order `(−ord a)₊`, `o_ξ` the zero
order at the window point `ξ` (`0` at a regular point).  The window points are the class nodes `y` with
`−A₀ ≤ y < y₀`; `δ(C)` records them: `NodeDatum.startLow` (the regular nodes of `[−A₀, T_min]`) and
`NodeDatum.startCnts` (per window of `wins`, the nodes with `y ≥ −A₀`).  The cap is therefore a function of
`δ(C)` (`capN`), equal to the cap of the class matrix (`capN_datum`), and `rungsL3 F δ(C) h`, `rowL3` take no
cap argument.  The generic list with an explicit cap `c` is `rungsCap`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic

/-! ### The cap as a function of `δ(C)` (spec §3.3, L3) -/

/-- The first window of the datum holding the pole node: a pole profile and a class node.  Its net order
`zero − pole` is the order of the pole.  (`none` if there is no such window.) -/
def hitNet : List Win → Option ℤ
  | [] => none
  | w :: l => if 0 < w.pole ∧ 0 < w.cnt then some (w.zero - w.pole) else hitNet l

/-- The window sum of the cap over the windows before the pole window: for each window,
`#{class nodes of the window with y ≥ −A₀} · (J + 1 − zero)₊`, the pair `(window, start count)`. -/
def sumBefore (J : ℕ) : List (Win × ℕ) → ℕ
  | [] => 0
  | q :: l => if 0 < q.1.pole ∧ 0 < q.1.cnt then 0 else q.2 * (J + 1 - q.1.zero.toNat) + sumBefore J l

/-- **The cap of row L3 as a function of `δ(C)`** ([F1] Props 3.2, 3.3):
`min(L, Σ_{window points} (J + 1 − o)₊)` with `L = −(net order)` of the pole node and the window points the
class nodes `−A₀ ≤ y < y₀`: the regular nodes of `[−A₀, T_min]` (`startLow`, order `0`) and, window by window
below the pole window, the nodes of the window (`startCnts`) with the zero order of the window.  `0` if the
class has no pole. -/
def capN (d : NodeDatum) : ℕ :=
  match hitNet d.wins with
  | none => 0
  | some e =>
    if e < 0 then min (-e).toNat (d.startLow * (d.J + 1) + sumBefore d.J (d.wins.zip d.startCnts)) else 0

lemma hitNet_append {L1 : List Win} {h : Win} {L2 : List Win}
    (h1 : ∀ w ∈ L1, ¬(0 < w.pole ∧ 0 < w.cnt)) (hh : 0 < h.pole ∧ 0 < h.cnt) :
    hitNet (L1 ++ h :: L2) = some (h.zero - h.pole) := by
  induction L1 with
  | nil => simp [hitNet, hh]
  | cons w l ih =>
    simp only [List.cons_append, hitNet]
    rw [if_neg (h1 w (by simp))]
    exact ih (fun w' hw' => h1 w' (by simp [hw']))

lemma hitNet_spec {L : List Win} {e : ℤ} (h : hitNet L = some e) :
    ∃ w ∈ L, 0 < w.pole ∧ 0 < w.cnt ∧ e = w.zero - w.pole := by
  induction L with
  | nil => simp [hitNet] at h
  | cons w l ih =>
    simp only [hitNet] at h
    split_ifs at h with hw
    · exact ⟨w, by simp, hw.1, hw.2, (Option.some.inj h).symm⟩
    · obtain ⟨w', hw', h1, h2, h3⟩ := ih h
      exact ⟨w', List.mem_cons_of_mem _ hw', h1, h2, h3⟩

lemma sumBefore_append (J : ℕ) {L1 : List (Win × ℕ)} {h : Win × ℕ} {L2 : List (Win × ℕ)}
    (h1 : ∀ q ∈ L1, ¬(0 < q.1.pole ∧ 0 < q.1.cnt)) (hh : 0 < h.1.pole ∧ 0 < h.1.cnt) :
    sumBefore J (L1 ++ h :: L2) = (L1.map fun q => q.2 * (J + 1 - q.1.zero.toNat)).sum := by
  induction L1 with
  | nil => simp [sumBefore, hh]
  | cons q l ih =>
    simp only [List.cons_append, sumBefore, List.map_cons, List.sum_cons]
    rw [if_neg (h1 q (by simp))]
    rw [ih (fun q' hq' => h1 q' (by simp [hq']))]

lemma hitNet_map_shape (L : List Win) : hitNet (L.map Win.shape) = hitNet L := by
  induction L with
  | nil => rfl
  | cons w l ih => simp only [List.map_cons, hitNet, Win.shape, ih]

lemma sumBefore_map_shape (J : ℕ) :
    ∀ (L : List Win) (S : List ℕ), sumBefore J ((L.map Win.shape).zip S) = sumBefore J (L.zip S)
  | [], _ => rfl
  | w :: l, [] => by simp [sumBefore]
  | w :: l, s :: ss => by
    simp only [List.map_cons, List.zip_cons_cons, sumBefore, Win.shape, sumBefore_map_shape J l ss]

/-- The cap reads no coefficient sum. -/
lemma capN_shape (d : NodeDatum) : capN d.shape = capN d := by
  simp only [capN, NodeDatum.shape, hitNet_map_shape, sumBefore_map_shape]

/-! ### The cap on the reflected spine (spec §3.3, A5), as a function of `δ(C)` and the start -/

/-- The right end of the first window holding the pole node (a pole profile and a class node). -/
def hitHi : List Win → Option ℚ
  | [] => none
  | w :: l => if 0 < w.pole ∧ 0 < w.cnt then some w.hi else hitHi l

lemma hitHi_append {L1 : List Win} {h : Win} {L2 : List Win}
    (h1 : ∀ w ∈ L1, ¬(0 < w.pole ∧ 0 < w.cnt)) (hh : 0 < h.pole ∧ 0 < h.cnt) :
    hitHi (L1 ++ h :: L2) = some h.hi := by
  induction L1 with
  | nil => simp [hitHi, hh]
  | cons w l ih =>
    simp only [List.cons_append, hitHi]
    rw [if_neg (h1 w (by simp))]
    exact ih (fun w' hw' => h1 w' (by simp [hw']))

lemma hitHi_map_shape (L : List Win) : hitHi (L.map Win.shape) = hitHi L := by
  induction L with
  | nil => rfl
  | cons w l ih => simp only [List.map_cons, hitHi, Win.shape, ih]

/-- The window sum of the reflected cap: the class nodes of the windows ending at or before `T`, except the
pole node (the pole window has the pole as its only node), weighted by `(J + 1 − zero)₊`. -/
def sumRefl (J : ℕ) (T : ℚ) : List Win → ℕ
  | [] => 0
  | w :: l =>
    (if (0 < w.pole ∧ 0 < w.cnt) ∨ ¬ (w.hi ≤ T) then 0 else w.cnt * (J + 1 - w.zero.toNat))
      + sumRefl J T l

lemma sumRefl_map_shape (J : ℕ) (T : ℚ) (L : List Win) :
    sumRefl J T (L.map Win.shape) = sumRefl J T L := by
  induction L with
  | nil => rfl
  | cons w l ih => simp only [List.map_cons, sumRefl, Win.shape, ih]

/-- **The cap of row L3 on the reflected spine as a function of `δ(C)` and the start `A₀`** (spec §3.3):
`min(L, lowCnt · (J + 1) + Σ_{windows ≤ T} cnt · (J + 1 − zero)₊)` with `L` the pole order of the pole
window and `T = max(A₀, right end of the pole window)`; `0` if the class has no pole or no start. -/
def capNRefl (F : NodeFamily) (d : NodeDatum) : ℕ :=
  match F.start, hitNet d.wins, hitHi d.wins with
  | some A0, some e, some hi =>
    if e < 0 then min (-e).toNat (d.lowCnt * (d.J + 1) + sumRefl d.J (max A0 hi) d.wins) else 0
  | _, _, _ => 0

lemma capNRefl_shape (F : NodeFamily) (d : NodeDatum) : capNRefl F d.shape = capNRefl F d := by
  simp only [capNRefl, NodeDatum.shape, hitNet_map_shape, hitHi_map_shape, sumRefl_map_shape]

/-- **The cap of row L3** (one row for both spines): the one-sided cap `capN` of the datum, or, for a
reflected family, the cap of the two mirror windows `capNRefl`. -/
def capL3 (F : NodeFamily) (d : NodeDatum) : ℕ :=
  if F.reflection = true then capNRefl F d else capN d

lemma capL3_shape (F : NodeFamily) (d : NodeDatum) : capL3 F d.shape = capL3 F d := by
  unfold capL3
  rw [capN_shape, capNRefl_shape]

/-- The guard of L3: a start `A₀`, one pole node, not dead. -/
def guardL3 (F : NodeFamily) (d : NodeDatum) : Prop :=
  F.start.isSome = true ∧ d.poleSlots = 1 ∧ d.dead = false

/-- The number of zeros after the cap `c`: up to the class rank when the family truncates, else `h`. -/
def tailLen (F : NodeFamily) (d : NodeDatum) (c h : ℕ) : ℕ :=
  if F.truncateAtDim then d.dim - c else h

/-- Row L3 with the cap `c`: the first `c` rungs of the base row, then zeros. -/
def rungsCap (F : NodeFamily) (d : NodeDatum) (c h : ℕ) : List ℤ :=
  (baseRungs F d h).take c ++ List.replicate (tailLen F d c h) 0

/-- Row L3 of the local table, for the cap `c` of the class (`capFam`). -/
def rowCap (c : ℕ) : LocalRow := { guard := guardL3, rungs := fun F d h => rungsCap F d c h }

theorem rungsCap_length (F : NodeFamily) (d : NodeDatum) (c h : ℕ) :
    (rungsCap F d c h).length = min c (listLen F d h) + tailLen F d c h := by
  simp [rungsCap, length_baseRungs]

/-- **Rungs `0` from the cap index**: past the first `min(cap, m)` rungs the list is all zeros. -/
theorem rungsCap_drop (F : NodeFamily) (d : NodeDatum) (c h : ℕ) :
    (rungsCap F d c h).drop (min c (listLen F d h)) = List.replicate (tailLen F d c h) 0 := by
  unfold rungsCap
  apply List.drop_left'
  simp [length_baseRungs]

/-- The first `min(cap, m)` rungs are those of the base row. -/
theorem rungsCap_take (F : NodeFamily) (d : NodeDatum) (c h : ℕ) :
    (rungsCap F d c h).take (min c (listLen F d h)) = (baseRungs F d h).take c := by
  unfold rungsCap
  apply List.take_left'
  simp [length_baseRungs]

/-- Closed count, base row L1. -/
theorem rungsCap_rcnt_g (F : NodeFamily) (d : NodeDatum) (c h : ℕ) (hg : ¬(F.reflection = true ∧ d.Parity ∧ F.L2Case))
    (v : ℤ) :
    rcnt (rungsCap F d c h) v
      = min (min c (listLen F d h)) ((v - d.level) / 2 + 1).toNat
        + (if 0 ≤ v then tailLen F d c h else 0) := by
  unfold rungsCap baseRungs
  rw [if_neg hg, take_lin, rcnt_append, rcnt_lin, rcnt_replicate_zero]

/-- Closed sum, base row L1. -/
theorem rungsCap_rsum_g (F : NodeFamily) (d : NodeDatum) (c h : ℕ) (hg : ¬(F.reflection = true ∧ d.Parity ∧ F.L2Case))
    (v : ℤ) :
    rsum (rungsCap F d c h) v
      = (min (min c (listLen F d h)) ((v - d.level) / 2 + 1).toNat : ℕ) * d.level
        + (min (min c (listLen F d h)) ((v - d.level) / 2 + 1).toNat : ℕ)
          * ((min (min c (listLen F d h)) ((v - d.level) / 2 + 1).toNat : ℕ) - 1 : ℤ) := by
  unfold rungsCap baseRungs
  rw [if_neg hg, take_lin, rsum_append, rsum_lin, rsum_replicate_zero, add_zero]

/-- Closed count, base row L2 (reflected parity class). -/
theorem rungsCap_rcnt_s (F : NodeFamily) (d : NodeDatum) (c h : ℕ) (hs : F.reflection = true ∧ d.Parity ∧ F.L2Case)
    (v : ℤ) :
    rcnt (rungsCap F d c h) v
      = min (min c (listLen F d h)) (k2 d.level v) + (if 0 ≤ v then tailLen F d c h else 0) := by
  unfold rungsCap baseRungs
  rw [if_pos hs, take_lin2, rcnt_append, rcnt_lin2, rcnt_replicate_zero]

/-- Closed sum, base row L2. -/
theorem rungsCap_rsum_s (F : NodeFamily) (d : NodeDatum) (c h : ℕ) (hs : F.reflection = true ∧ d.Parity ∧ F.L2Case)
    (v : ℤ) :
    rsum (rungsCap F d c h) v = s2 d.level (min (min c (listLen F d h)) (k2 d.level v)) := by
  unfold rungsCap baseRungs
  rw [if_pos hs, take_lin2, rsum_append, rsum_lin2, rsum_replicate_zero, add_zero]

/-- The row reads no coefficient sum. -/
theorem rungsCap_shape (F : NodeFamily) (d : NodeDatum) (c h : ℕ) :
    rungsCap F d.shape c h = rungsCap F d c h := by
  have ht : tailLen F d.shape c h = tailLen F d c h := by
    simp [tailLen, NodeDatum.dim_shape]
  unfold rungsCap
  rw [ht, baseRungs_shape]

/-- The entries of the L3 list (non-reflected base row): `e + 2i` below `min(cap, m)`, `0` after. -/
theorem rungsCap_getElem (F : NodeFamily) (d : NodeDatum) (c h : ℕ) (hF : F.reflection = false)
    (i : ℕ) (hi : i < (rungsCap F d c h).length) :
    (rungsCap F d c h)[i] = cappedRung (fun i : ℕ => d.level + 2 * (i : ℤ))
      (min c (listLen F d h)) i := by
  have hb : baseRungs F d h = lin d.level (listLen F d h) := by
    unfold baseRungs
    rw [if_neg (by simp [hF])]
  have e : rungsCap F d c h =
      lin d.level (min c (listLen F d h)) ++ List.replicate (tailLen F d c h) 0 := by
    unfold rungsCap
    rw [hb, take_lin]
  revert hi
  rw [e]
  intro hi
  unfold cappedRung
  by_cases h1 : i < min c (listLen F d h)
  · rw [if_pos h1, List.getElem_append_left (by simp [lin]; omega)]
    exact getElem_ariL _ _ _ _
  · rw [if_neg h1, List.getElem_append_right (by simp [lin]; omega)]
    simp

/-- **Row L3 of the local table**: the first `capN δ(C)` rungs of the base row, then zeros.  A function of
`(F, δ(C), h)` alone. -/
def rungsL3 (F : NodeFamily) (d : NodeDatum) (h : ℕ) : List ℤ := rungsCap F d (capL3 F d) h

/-- Row L3 of the local table. -/
def rowL3 : LocalRow := { guard := guardL3, rungs := rungsL3 }

theorem rungsL3_length (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (rungsL3 F d h).length = min (capL3 F d) (listLen F d h) + tailLen F d (capL3 F d) h :=
  rungsCap_length F d (capL3 F d) h

theorem rungsL3_drop (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (rungsL3 F d h).drop (min (capL3 F d) (listLen F d h)) = List.replicate (tailLen F d (capL3 F d) h) 0 :=
  rungsCap_drop F d (capL3 F d) h

theorem rungsL3_take (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (rungsL3 F d h).take (min (capL3 F d) (listLen F d h)) = (baseRungs F d h).take (capL3 F d) :=
  rungsCap_take F d (capL3 F d) h

theorem rungsL3_rcnt_g (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hg : ¬(F.reflection = true ∧ d.Parity ∧ F.L2Case))
    (v : ℤ) :
    rcnt (rungsL3 F d h) v
      = min (min (capL3 F d) (listLen F d h)) ((v - d.level) / 2 + 1).toNat
        + (if 0 ≤ v then tailLen F d (capL3 F d) h else 0) :=
  rungsCap_rcnt_g F d (capL3 F d) h hg v

theorem rungsL3_rsum_g (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hg : ¬(F.reflection = true ∧ d.Parity ∧ F.L2Case))
    (v : ℤ) :
    rsum (rungsL3 F d h) v
      = (min (min (capL3 F d) (listLen F d h)) ((v - d.level) / 2 + 1).toNat : ℕ) * d.level
        + (min (min (capL3 F d) (listLen F d h)) ((v - d.level) / 2 + 1).toNat : ℕ)
          * ((min (min (capL3 F d) (listLen F d h)) ((v - d.level) / 2 + 1).toNat : ℕ) - 1 : ℤ) :=
  rungsCap_rsum_g F d (capL3 F d) h hg v

theorem rungsL3_rcnt_s (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hs : F.reflection = true ∧ d.Parity ∧ F.L2Case)
    (v : ℤ) :
    rcnt (rungsL3 F d h) v
      = min (min (capL3 F d) (listLen F d h)) (k2 d.level v) + (if 0 ≤ v then tailLen F d (capL3 F d) h else 0) :=
  rungsCap_rcnt_s F d (capL3 F d) h hs v

theorem rungsL3_rsum_s (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hs : F.reflection = true ∧ d.Parity ∧ F.L2Case)
    (v : ℤ) :
    rsum (rungsL3 F d h) v = s2 d.level (min (min (capL3 F d) (listLen F d h)) (k2 d.level v)) :=
  rungsCap_rsum_s F d (capL3 F d) h hs v

/-- The row reads no coefficient sum. -/
theorem rungsL3_shape (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    rungsL3 F d.shape h = rungsL3 F d h := by
  unfold rungsL3
  rw [capL3_shape]
  exact rungsCap_shape F d (capL3 F d) h

/-- The entries of the L3 list (non-reflected base row): `e + 2i` below `min(cap, m)`, `0` after. -/
theorem rungsL3_getElem (F : NodeFamily) (d : NodeDatum) (h : ℕ) (hF : F.reflection = false)
    (i : ℕ) (hi : i < (rungsL3 F d h).length) :
    (rungsL3 F d h)[i] = cappedRung (fun i : ℕ => d.level + 2 * (i : ℤ))
      (min (capL3 F d) (listLen F d h)) i :=
  rungsCap_getElem F d (capL3 F d) h hF i hi

/-! ### The family side: the single pole of a class and the cap -/

section FamilyBridge

variable (F : NodeFamily) {n p : ℕ}

lemma mem_cls_ofFamily_neg (r b : ℤ) :
    b ∈ (Conf.ofFamily F n).cls p (-r) ↔ (-b) ∈ (Conf.ofFamilyPos F n).cls p r := by
  unfold Conf.ofFamily
  rw [Conf.cls_neg]
  simp [Finset.mem_map_equiv]

/-- The sum of a window-constant function over the class nodes is read from the datum windows. -/
theorem NodeFamily.sum_classNodes_datumAt {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) (g : ℚ → ℤ)
    (hg : ∀ w ∈ F.windowEnds, ∀ y ∈ Set.Ioc w.1 w.2, g y = g w.2) :
    ∑ y ∈ F.classNodes hx b, g y
      = ((F.datumAt n x b).wins.map fun w => g w.hi * (w.cnt : ℤ)).sum := by
  have key := sort_map_windows (Cls F.reflection b x) g F.windowEnds F.windowEnds_pairwise
    (fun w _ => finite_Cls_inter_Ioc hx F.reflection b w.1 w.2) hg
    (F.classNodes hx b) (F.mem_classNodes hx b)
  have hsum : (((F.classNodes hx b).sort (· ≤ ·)).map g).sum = ∑ y ∈ F.classNodes hx b, g y := by
    rw [(List.Perm.map g (Finset.sort_perm_toList (F.classNodes hx b) (· ≤ ·))).sum_eq,
      Finset.sum_map_toList]
  rw [← hsum, key]
  unfold NodeFamily.datumAt
  show _ = (((F.windowEnds.map fun w => F.win n x b w.1 w.2)).map
      (fun w => g w.hi * (w.cnt : ℤ))).sum
  generalize F.windowEnds = L
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, List.sum_replicate,
      nsmul_eq_mul, ← ih]
    simp only [NodeFamily.win_cnt_eq]
    show ((Cls F.reflection b x ∩ Set.Ioc w.1 w.2).ncard : ℤ) * g w.2 + _ =
      g w.2 * ((Cls F.reflection b x ∩ Set.Ioc w.1 w.2).ncard : ℤ) + _
    ring

/-- The pole slots of the datum are the number of class nodes with a pole segment. -/
theorem poleSlots_datumAt {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) :
    ((F.datumAt n x b).poleSlots : ℤ)
      = ∑ y ∈ F.classNodes hx b, if 0 < F.pprof y then (1 : ℤ) else 0 := by
  rw [NodeFamily.sum_classNodes_datumAt F hx n b _ (fun w hw y hy => by
    rw [F.pprof_eq_of_mem_windowEnds hw hy.1 hy.2])]
  unfold NodeDatum.poleSlots NodeFamily.datumAt
  show _ = (((F.windowEnds.map fun w => F.win n x b w.1 w.2)).map
      (fun w => (if 0 < F.pprof w.hi then (1 : ℤ) else 0) * (w.cnt : ℤ))).sum
  generalize F.windowEnds = L
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    congr 1
    have e1 : (F.win n x b w.1 w.2).pole = F.pprof w.2 := rfl
    have e2 : (F.win n x b w.1 w.2).hi = w.2 := rfl
    rw [e1, e2]
    split_ifs <;> simp

/-- **The pole slots of the datum count the class points with a pole segment**:
`d.poleSlots = #{j ∈ cls_p(r) : pprof(j/n) > 0}`. -/
theorem poleSlots_ofFamily (hF : F.reflection = false) (hn : 0 < n) (hp : 0 < p) (r : ℤ) :
    ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots : ℤ)
      = (((Conf.ofFamilyPos F n).cls p r).filter fun j : ℤ => 0 < F.pprof ((j : ℚ) / n)).card := by
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < n := by exact_mod_cast hn
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  have hdat : F.datum n ((p : ℚ) / n) ((r : ℚ) / n)
      = F.datumAt n ((p : ℚ) / n) (rep1 ((p : ℚ) / n) ((r : ℚ) / n)) := by
    simp [NodeFamily.datum, rep, hF]
  rw [hdat, poleSlots_datumAt F hx n,
    ← sum_class_ofFamilyPos F hF hn hp r (fun y => if 0 < F.pprof y then (1 : ℤ) else 0)
      (fun y hy => by simp [F.pprof_eq_zero_of_notMem hy]),
    Finset.sum_boole]

end FamilyBridge

section CapBridge

variable (F : NodeFamily)

lemma NodeFamily.tmin_le {t : ℚ} (ht : t ∈ F.thresholdSet) : F.tmin ≤ t := by
  have hne : F.thresholdSet.Nonempty := ⟨t, ht⟩
  unfold NodeFamily.tmin
  rw [dif_pos hne]
  exact Finset.min'_le _ _ ht

lemma NodeFamily.tmin_lt_of_mem_support {y : ℚ} (hy : y ∈ F.support) : F.tmin < y := by
  obtain ⟨s, hs, h1, _⟩ := hy
  exact lt_of_le_of_lt (F.tmin_le (F.lo_mem_thresholdSet hs)) h1

lemma NodeFamily.profile_eq_zero_of_le_tmin {y : ℚ} (hy : y ≤ F.tmin) : F.profile y = 0 :=
  profile_eq_zero_of_notMem F (fun h => absurd (F.tmin_lt_of_mem_support h) (not_lt.mpr hy))

/-- A point strictly above a threshold and at most a threshold lies in an elementary window. -/
lemma NodeFamily.exists_window_of_between {y t1 t2 : ℚ} (h1 : t1 ∈ F.thresholdSet)
    (h2 : t2 ∈ F.thresholdSet) (hy1 : t1 < y) (hy2 : y ≤ t2) :
    ∃ w ∈ F.windowEnds, w.1 < y ∧ y ≤ w.2 := by
  have hne : (F.thresholdSet.filter (y ≤ ·)).Nonempty :=
    ⟨t2, Finset.mem_filter.mpr ⟨h2, hy2⟩⟩
  have hbm := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hbm
  generalize hbdef : (F.thresholdSet.filter (y ≤ ·)).min' hne = b at hbm
  have hne' : (F.thresholdSet.filter (· < b)).Nonempty :=
    ⟨t1, Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le hy1 hbm.2⟩⟩
  have hw : F.windowOf b = some ((F.thresholdSet.filter (· < b)).max' hne', b) := by
    unfold NodeFamily.windowOf; rw [dif_pos hne']
  refine ⟨_, List.mem_filterMap.mpr ⟨b, ?_, hw⟩, ?_, hbm.2⟩
  · rw [Finset.mem_sort]; exact hbm.1
  · have hm := Finset.max'_mem _ hne'
    rw [Finset.mem_filter] at hm
    by_contra hcon
    have hyle : y ≤ (F.thresholdSet.filter (· < b)).max' hne' := not_lt.mp hcon
    have hbb : b ≤ (F.thresholdSet.filter (· < b)).max' hne' :=
      hbdef.symm.le.trans (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm.1, hyle⟩))
    exact absurd hm.2 (not_lt.mpr hbb)

lemma node_cast {n p : ℕ} (r : ℤ) {y : ℚ} (hy : y ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n)) :
    ∃ j : ℤ, y = (j : ℚ) / n ∧ (p : ℤ) ∣ j - r := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨r + (p : ℤ) * k, ?_, ⟨k, by ring⟩⟩
  rw [hk]; push_cast; ring

/-- The class nodes `y` and `y₀` with a pole profile coincide when the class has one pole slot. -/
lemma pole_node_unique (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hslots : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots = 1) {y y0 : ℚ}
    (hy : y ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n)) (hy0 : y0 ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n))
    (hpy : 0 < F.pprof y) (hpy0 : 0 < F.pprof y0) : y = y0 := by
  have hcard := poleSlots_ofFamily F hF hn hp r
  rw [hslots] at hcard
  have hc1 : (((Conf.ofFamilyPos F n).cls p r).filter
      fun j : ℤ => 0 < F.pprof ((j : ℚ) / n)).card = 1 := by
    exact_mod_cast hcard.symm
  have hmem : ∀ z : ℚ, z ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n) → 0 < F.pprof z →
      ∃ j : ℤ, z = (j : ℚ) / n ∧ j ∈ ((Conf.ofFamilyPos F n).cls p r).filter
        fun j : ℤ => 0 < F.pprof ((j : ℚ) / n) := by
    intro z hz hpz
    obtain ⟨j, rfl, hj⟩ := node_cast r hz
    refine ⟨j, rfl, ?_⟩
    rw [Finset.mem_filter, Conf.mem_cls]
    refine ⟨⟨?_, ?_⟩, hpz⟩
    · rw [Conf.mem_pts_ofFamilyPos F hn]
      by_contra hns
      rw [F.pprof_eq_zero_of_notMem hns] at hpz
      exact lt_irrefl _ hpz
    · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hj)
  obtain ⟨j, rfl, hj⟩ := hmem y hy hpy
  obtain ⟨j0, rfl, hj0⟩ := hmem y0 hy0 hpy0
  have := Finset.card_le_one.mp (le_of_eq hc1) _ hj _ hj0
  rw [this]

/-! ### The window points as nodes -/

/-- The window points of the pole `a`: the nodes `y = −(a + i)/n`, `p ∣ i`, `1 ≤ i ≤ win a`. -/
noncomputable def winNodes (n p : ℕ) (a : ℤ) : Finset ℚ :=
  (winPts p ((Conf.ofFamily F n).win a)).image (fun i : ℕ => (((-(a + (i : ℤ)) : ℤ) : ℚ)) / n)

lemma node_inj {n : ℕ} (hn : 0 < n) (a : ℤ) :
    Function.Injective (fun i : ℕ => (((-(a + (i : ℤ)) : ℤ) : ℚ)) / n) := by
  intro i i' h
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := (div_left_inj' hn').mp h
  have h2 : (-(a + (i : ℤ))) = -(a + (i' : ℤ)) := by exact_mod_cast h1
  omega

lemma zOrd_ofFamily {n : ℕ} (hn : 0 < n) (a : ℤ) (i : ℕ) :
    zOrd (Conf.ofFamily F n) a i = (F.profile ((((-(a + (i : ℤ)) : ℤ) : ℚ)) / n)).toNat := by
  unfold zOrd
  by_cases hm : a + (i : ℤ) ∈ (Conf.ofFamily F n).pts
  · rw [if_pos hm]; rfl
  · rw [if_neg hm]
    have : (((-(a + (i : ℤ)) : ℤ) : ℚ)) / n ∉ F.support :=
      fun h => hm ((Conf.mem_pts_ofFamily F hn _).mpr h)
    rw [profile_eq_zero_of_notMem F this]
    rfl

lemma capWin_eq_sum {n : ℕ} (hn : 0 < n) (J p : ℕ) (a : ℤ) :
    capWin (Conf.ofFamily F n) J p a = ∑ y ∈ winNodes F n p a, (J + 1 - (F.profile y).toNat) := by
  unfold capWin winNodes
  rw [Finset.sum_image (fun i _ i' _ h => node_inj hn a h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zOrd_ofFamily F hn a i]

lemma mem_winNodes {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {A0 : ℚ} (hA : F.start = some A0) (r a : ℤ)
    (ha : a ∈ (Conf.ofFamily F n).cls p (-r)) (y : ℚ) :
    y ∈ winNodes F n p a ↔
      (y ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∧ -A0 ≤ y ∧ y < (((-a : ℤ) : ℚ)) / n) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hk0 : F.k0 n = ⌊(n : ℚ) * A0⌋ + 1 := by unfold NodeFamily.k0; rw [hA]
  have hwin := Conf.ofFamily_win F n a
  have hdvd : (p : ℤ) ∣ a + r := by
    have h1 := (Conf.mem_cls.mp ha).2
    have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1
    have h3 : a - -r = a + r := by ring
    rw [h3] at h2
    exact Int.dvd_of_emod_eq_zero h2
  unfold winNodes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' := Finset.mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi'.1
    have hpi : (p : ℤ) ∣ (i : ℤ) := Int.natCast_dvd_natCast.mpr hi'.2
    rw [hwin] at hi2
    have hN : (i : ℤ) ≤ F.k0 n - 1 - a := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_Cls1_div_iff hn hp]
      have : (-(a + (i : ℤ)) - r) = -((a + r) + (i : ℤ)) := by ring
      rw [this, dvd_neg]
      exact dvd_add hdvd hpi
    · have hj : -⌊(n : ℚ) * A0⌋ ≤ -(a + (i : ℤ)) := by omega
      have hfl : ((⌊(n : ℚ) * A0⌋ : ℤ) : ℚ) ≤ (n : ℚ) * A0 := Int.floor_le _
      have hj' : (-((⌊(n : ℚ) * A0⌋ : ℤ) : ℚ)) ≤ (((-(a + (i : ℤ)) : ℤ)) : ℚ) := by
        exact_mod_cast hj
      rw [le_div_iff₀ hn']
      linarith
    · rw [div_lt_div_iff_of_pos_right hn']
      exact_mod_cast (show -(a + (i : ℤ)) < -a by omega)
  · rintro ⟨hy1, hy2, hy3⟩
    obtain ⟨j, hyj, hjd⟩ := node_cast r hy1
    subst hyj
    have hlt : j < -a := by
      rw [div_lt_div_iff_of_pos_right hn'] at hy3
      exact_mod_cast hy3
    have hge : -⌊(n : ℚ) * A0⌋ ≤ j := by
      rw [le_div_iff₀ hn'] at hy2
      have h5 : (((-j : ℤ)) : ℚ) ≤ (n : ℚ) * A0 := by push_cast; linarith
      have h6 := Int.le_floor.mpr h5
      omega
    have hnn : ((-a - j).toNat : ℤ) = -a - j := Int.toNat_of_nonneg (by omega)
    refine ⟨(-a - j).toNat, ?_, ?_⟩
    · rw [winPts, Finset.mem_filter, Finset.mem_Icc, hwin]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      apply Int.natCast_dvd_natCast.mp
      rw [hnn]
      have h7 : -a - j = -((a + r) + (j - r)) := by ring
      rw [h7, dvd_neg]
      exact dvd_add hdvd hjd
    · show (((-(a + (((-a - j).toNat : ℕ) : ℤ)) : ℤ) : ℚ)) / n = (j : ℚ) / n
      rw [hnn]
      have e : -(a + (-a - j)) = j := by ring
      rw [e]

/-! ### The window sum, split into the low region and the windows -/

lemma flatMap_replicate_sum {α : Type*} (L : List α) (c : α → ℕ) (v : α → ℤ) :
    (L.flatMap fun w => List.replicate (c w) (v w)).sum = (L.map fun w => (c w : ℤ) * v w).sum := by
  induction L with
  | nil => simp
  | cons w l ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_replicate, nsmul_eq_mul, List.map_cons,
      List.sum_cons, ih]

/-- **The window sum of the cap, in the datum's terms**: the regular nodes `−A₀ ≤ y ≤ T_min` (order `0`)
plus, window by window, `#{class nodes of the window with −A₀ ≤ y < y₀} · g(window)`. -/
lemma capWin_split {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) {A0 : ℚ}
    (hA : F.start = some A0) (a : ℤ) (ha : a ∈ (Conf.ofFamily F n).cls p (-r))
    (hord : (Conf.ofFamily F n).ord a < 0) (y0 : ℚ) (hy0 : y0 = (((-a : ℤ) : ℚ)) / n) (J : ℕ) :
    ((capWin (Conf.ofFamily F n) J p a : ℕ) : ℤ) =
      (((winNodes F n p a).filter (· ≤ F.tmin)).card : ℤ) * ((J : ℤ) + 1) +
        (F.windowEnds.map fun w =>
          ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩
              Set.Iio y0) ∩ Set.Ioc w.1 w.2).ncard : ℤ) *
            ((J + 1 - (F.profile w.2).toNat : ℕ) : ℤ)).sum := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  subst hy0
  set y0 : ℚ := (((-a : ℤ) : ℚ)) / n with hy0'
  have hy0prof : F.profile y0 = (Conf.ofFamily F n).ord a := rfl
  have hy0supp : y0 ∈ F.support := by
    by_contra h
    have := profile_eq_zero_of_notMem F h
    omega
  obtain ⟨s0, hs0, hs0lo, hs0hi⟩ := hy0supp
  have hthr : F.thresholdSet.Nonempty := ⟨s0.hi, F.hi_mem_thresholdSet hs0⟩
  have htmin := F.tmin_mem hthr
  set g : ℚ → ℤ := fun y => ((J + 1 - (F.profile y).toNat : ℕ) : ℤ) with hg
  rw [capWin_eq_sum F hn, Nat.cast_sum]
  change ∑ y ∈ winNodes F n p a, g y = _
  rw [← Finset.sum_filter_add_sum_filter_not (winNodes F n p a) (· ≤ F.tmin) g]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => ((J : ℤ) + 1))]
    · rw [Finset.sum_const, nsmul_eq_mul]
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      simp only [hg, F.profile_eq_zero_of_le_tmin hy']
      simp
  · set S := (winNodes F n p a).filter (fun y => ¬ y ≤ F.tmin) with hS
    have hSmem : ∀ y, y ∈ S ↔ ∃ w ∈ F.windowEnds,
        y ∈ ((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∧ w.1 < y ∧ y ≤ w.2 := by
      intro y
      rw [hS, Finset.mem_filter, mem_winNodes F hn hp hA r a ha]
      constructor
      · rintro ⟨⟨hcl, hge, hlt⟩, hnle⟩
        have htl : F.tmin < y := lt_of_not_ge hnle
        obtain ⟨w, hw, h1, h2⟩ := F.exists_window_of_between htmin (F.hi_mem_thresholdSet hs0) htl
          (le_trans hlt.le hs0hi)
        exact ⟨w, hw, ⟨⟨hcl, hge⟩, hlt⟩, h1, h2⟩
      · rintro ⟨w, hw, ⟨⟨hcl, hge⟩, hlt⟩, h1, h2⟩
        refine ⟨⟨hcl, hge, hlt⟩, ?_⟩
        have := (NodeFamily.mem_windowEnds hw).2.1
        exact not_le.mpr (lt_of_le_of_lt (F.tmin_le this) h1)
    have key := sort_map_windows
      ((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) g F.windowEnds
      F.windowEnds_pairwise
      (fun w _ => (finite_Cls1_inter_Ioc hx _ _ _).subset
        (fun y hy => ⟨hy.1.1.1, hy.2⟩))
      (fun w hw y hy => by
        simp only [hg]
        rw [F.profile_eq_of_mem_windowEnds hw hy.1 hy.2]
        rfl)
      S hSmem
    have hsum : ((S.sort (· ≤ ·)).map g).sum = ∑ y ∈ S, g y := by
      rw [(List.Perm.map g (Finset.sort_perm_toList S (· ≤ ·))).sum_eq, Finset.sum_map_toList]
    rw [← hsum, key, flatMap_replicate_sum]



end CapBridge


section Final

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

open Classical in
/-- **The cap of the class** of `Conf.ofFamily F n` at `p`, `−r`: `min(L, Σ_ξ (J + 1 − o_ξ)₊)` at the pole `a`
of the class ([F1] Props 3.2, 3.3; `capConf`), `0` if the class has no pole. -/
noncomputable def capFam (F : NodeFamily) (n p : ℕ) (r : ℤ) : ℕ :=
  if h : ∃ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).ord a < 0 then
    capConf (Conf.ofFamily F n) F.J p h.choose
  else 0

/-- One pole slot means one pole point in the class. -/
lemma single_pole (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hslots : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots = 1) {a b : ℤ}
    (ha : a ∈ (Conf.ofFamily F n).cls p (-r) ∧ (Conf.ofFamily F n).ord a < 0)
    (hb : b ∈ (Conf.ofFamily F n).cls p (-r) ∧ (Conf.ofFamily F n).ord b < 0) : a = b := by
  have hcard := poleSlots_ofFamily F hF hn hp r
  rw [hslots] at hcard
  have hc1 : (((Conf.ofFamilyPos F n).cls p r).filter fun j : ℤ => 0 < F.pprof ((j : ℚ) / n)).card = 1 := by
    exact_mod_cast hcard.symm
  have hmem : ∀ x, x ∈ (Conf.ofFamily F n).cls p (-r) ∧ (Conf.ofFamily F n).ord x < 0 →
      (-x) ∈ ((Conf.ofFamilyPos F n).cls p r).filter fun j : ℤ => 0 < F.pprof ((j : ℚ) / n) := by
    intro x hx
    rw [Finset.mem_filter, ← mem_cls_ofFamily_neg F r x]
    refine ⟨hx.1, ?_⟩
    have h1 := hx.2
    rw [Conf.ord_ofFamily] at h1
    have h2 := F.zprof_nonneg (((-x : ℤ) : ℚ) / n)
    unfold NodeFamily.profile at h1
    omega
  have := Finset.card_le_one.mp (le_of_eq hc1) _ (hmem a ha) _ (hmem b hb)
  omega

/-- **The cap of row L3 is a function of `δ(C)`**: for a started one-sided family and a class with one pole
slot, `capN δ(C)` is the window cap `capFam` of the class of `Conf.ofFamily F n` ([F1] Props 3.2, 3.3). -/
theorem capN_datum (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) {A0 : ℚ}
    (hA : F.start = some A0)
    (hslots : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots = 1) :
    capN (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) = capFam F n p r := by
  classical
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  have hslots0 := hslots
  have hdat : F.datum n ((p : ℚ) / n) ((r : ℚ) / n) =
      F.datumAt n ((p : ℚ) / n) (rep1 ((p : ℚ) / n) ((r : ℚ) / n)) := by
    simp [NodeFamily.datum, rep, hF]
  set x : ℚ := (p : ℚ) / n with hxdef
  set β : ℚ := rep1 x ((r : ℚ) / n) with hβ
  have hCls : ∀ y : ℚ, y ∈ Cls F.reflection β x ↔ y ∈ Cls1 ((r : ℚ) / n) x := by
    intro y
    have hbb : rep1 x β = rep1 x ((r : ℚ) / n) := by
      rw [hβ]; exact rep1_of_mem hx (rep1_nonneg hx _) (rep1_lt hx _)
    rw [hF, Cls_false, mem_Cls1_iff hx y β, mem_Cls1_iff hx y ((r : ℚ) / n), hbb]
  rw [hdat]
  by_cases hex : ∃ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).ord a < 0
  · have hex2 := hex
    obtain ⟨a, ha, hord⟩ := hex2
    have hcapFam : capFam F n p r = capConf (Conf.ofFamily F n) F.J p a := by
      unfold capFam
      rw [dif_pos hex]
      have := single_pole F hF hn hp r hslots0 hex.choose_spec ⟨ha, hord⟩
      rw [this]
    have hy0prof : F.profile ((((-a : ℤ) : ℚ)) / n) = (Conf.ofFamily F n).ord a := rfl
    have hy0supp : ((((-a : ℤ) : ℚ)) / n) ∈ F.support := by
      by_contra h
      have := profile_eq_zero_of_notMem F h
      omega
    have hy0cls : ((((-a : ℤ) : ℚ)) / n) ∈ Cls1 ((r : ℚ) / n) x := by
      have := (Conf.mem_cls_ofFamily_iff F hn hp r (-a)).mp (by rwa [neg_neg])
      exact this.2
    have hy0pole : 0 < F.pprof ((((-a : ℤ) : ℚ)) / n) := by
      have h1 := F.zprof_nonneg ((((-a : ℤ) : ℚ)) / n)
      have h2 : F.profile ((((-a : ℤ) : ℚ)) / n) < 0 := by rw [hy0prof]; exact hord
      unfold NodeFamily.profile at h2
      omega
    obtain ⟨y0, hy0⟩ : ∃ y0 : ℚ, y0 = (((-a : ℤ) : ℚ)) / n := ⟨_, rfl⟩
    rw [← hy0] at hy0prof hy0supp hy0cls hy0pole
    obtain ⟨wS, hwS, hw1, hw2⟩ := F.exists_window_of_mem_support hy0supp
    obtain ⟨s, t, hws⟩ := List.append_of_mem hwS
    have hpw : (s ++ wS :: t).Pairwise (fun w w' : ℚ × ℚ => w.2 ≤ w'.1) := by
      rw [← hws]; exact F.windowEnds_pairwise
    obtain ⟨hps, hpm, hpsm⟩ := List.pairwise_append.mp hpw
    have hs_lt : ∀ w ∈ s, w.2 < y0 := fun w hw =>
      lt_of_le_of_lt (hpsm w hw wS (by simp)) hw1
    have ht_ge : ∀ w ∈ t, y0 ≤ w.1 := fun w hw =>
      le_trans hw2 ((List.pairwise_cons.mp hpm).1 w hw)
    have hcntpos : ∀ (w : ℚ × ℚ) (y : ℚ), y ∈ Cls1 ((r : ℚ) / n) x → w.1 < y → y ≤ w.2 →
        0 < (F.win n x β w.1 w.2).cnt := by
      intro w y hy h1 h2
      show 0 < (Cls F.reflection β x ∩ Set.Ioc w.1 w.2).ncard
      rw [Set.ncard_pos (by rw [hF]; exact finite_Cls_inter_Ioc hx false β w.1 w.2)]
      exact ⟨y, (hCls y).mpr hy, h1, h2⟩
    have hnohit : ∀ w ∈ s, ¬(0 < F.pprof w.2 ∧ 0 < (F.win n x β w.1 w.2).cnt) := by
      intro w hw ⟨hp1, hc1⟩
      have hwm : w ∈ F.windowEnds := by rw [hws]; simp [hw]
      have hcnt : 0 < (Cls F.reflection β x ∩ Set.Ioc w.1 w.2).ncard := hc1
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hcnt.ne'
      obtain ⟨hycls, hy1, hy2⟩ := hy
      have hycl := (hCls y).mp hycls
      have hpy : 0 < F.pprof y := by rw [F.pprof_eq_of_mem_windowEnds hwm hy1 hy2]; exact hp1
      have h3 := pole_node_unique F hF hn hp r hslots0 hycl hy0cls hpy hy0pole
      have h4 := hs_lt w hw
      rw [h3] at hy2
      exact absurd hy2 (not_le.mpr h4)
    have hhitS : 0 < F.pprof wS.2 ∧ 0 < (F.win n x β wS.1 wS.2).cnt := by
      refine ⟨?_, hcntpos wS y0 hy0cls hw1 hw2⟩
      rw [← F.pprof_eq_of_mem_windowEnds hwS hw1 hw2]
      exact hy0pole
    -- the lists of the datum
    have hwins : (F.datumAt n x β).wins =
        s.map (fun w => F.win n x β w.1 w.2) ++ F.win n x β wS.1 wS.2 ::
          t.map (fun w => F.win n x β w.1 w.2) := by
      show F.windowEnds.map (fun w => F.win n x β w.1 w.2) = _
      rw [hws]; simp
    have hhit : hitNet (F.datumAt n x β).wins = some (F.zprof wS.2 - F.pprof wS.2) := by
      rw [hwins]
      exact hitNet_append (fun w hw => by
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
        exact hnohit w0 hw0) hhitS
    have hzip : (F.datumAt n x β).wins.zip (F.datumAt n x β).startCnts =
        s.map (fun w => (F.win n x β w.1 w.2, F.startCnt x β w)) ++
          (F.win n x β wS.1 wS.2, F.startCnt x β wS) ::
            t.map (fun w => (F.win n x β w.1 w.2, F.startCnt x β w)) := by
      show (F.windowEnds.map (fun w => F.win n x β w.1 w.2)).zip
        (F.windowEnds.map (fun w => F.startCnt x β w)) = _
      rw [List.zip_map', hws]; simp
    have hsumB : sumBefore F.J ((F.datumAt n x β).wins.zip (F.datumAt n x β).startCnts) =
        (s.map fun w => F.startCnt x β w * (F.J + 1 - (F.zprof w.2).toNat)).sum := by
      rw [hzip, sumBefore_append F.J (fun q hq => by
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hq
        exact hnohit w0 hw0) hhitS]
      rw [List.map_map]
      rfl
    have hthr : F.thresholdSet.Nonempty := by
      obtain ⟨s0, hs0, _⟩ := hy0supp
      exact ⟨s0.hi, F.hi_mem_thresholdSet hs0⟩
    have hlow : ((winNodes F n p a).filter (· ≤ F.tmin)).card = F.startLowCnt x β := by
      simp only [NodeFamily.startLowCnt, hA]
      rw [if_pos hthr]
      unfold lowCount
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici,
        mem_winNodes F hn hp hA r a ha, hCls, ← hy0]
      constructor
      · rintro ⟨⟨hcl, hge, _⟩, hle⟩
        exact ⟨⟨hcl, hle⟩, hge⟩
      · rintro ⟨⟨hcl, hle⟩, hge⟩
        exact ⟨⟨hcl, hge, lt_of_le_of_lt hle (F.tmin_lt_of_mem_support hy0supp)⟩, hle⟩
    have hsplit := capWin_split F hn hp r hA a ha hord y0 hy0 F.J
    rw [hws, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsplit
    have hcS : ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
        Set.Ioc wS.1 wS.2).ncard) = 0 := by
      have : ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
          Set.Ioc wS.1 wS.2)) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨⟨hcl, _⟩, hlt⟩, h1, h2⟩
        have hpy : 0 < F.pprof y := by
          rw [F.pprof_eq_of_mem_windowEnds hwS h1 h2, ← F.pprof_eq_of_mem_windowEnds hwS hw1 hw2]
          exact hy0pole
        exact absurd (pole_node_unique F hF hn hp r hslots0 hcl hy0cls hpy hy0pole) (ne_of_lt hlt)
      rw [this, Set.ncard_empty]
    have hsumt : (t.map fun w =>
        ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
          Set.Ioc w.1 w.2).ncard : ℤ) * ((F.J + 1 - (F.profile w.2).toNat : ℕ) : ℤ)).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have : ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
          Set.Ioc w.1 w.2)) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨_, hlt⟩, h1, _⟩
        exact absurd (lt_of_le_of_lt (ht_ge w hw) h1) (not_lt.mpr hlt.le)
      rw [this, Set.ncard_empty]
      simp
    have hsums : (s.map fun w =>
        ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
          Set.Ioc w.1 w.2).ncard : ℤ) * ((F.J + 1 - (F.profile w.2).toNat : ℕ) : ℤ)) =
        s.map fun w => ((F.startCnt x β w * (F.J + 1 - (F.zprof w.2).toNat) : ℕ) : ℤ) := by
      apply List.map_congr_left
      intro w hw
      have hwm : w ∈ F.windowEnds := by rw [hws]; simp [hw]
      have hset : ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
          Set.Ioc w.1 w.2)) = (Cls F.reflection β x ∩ Set.Ioc w.1 w.2 ∩ Set.Ici (-A0)) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_Ioc, hCls]
        constructor
        · rintro ⟨⟨⟨hcl, hge⟩, _⟩, h1, h2⟩
          exact ⟨⟨hcl, h1, h2⟩, hge⟩
        · rintro ⟨⟨hcl, h1, h2⟩, hge⟩
          exact ⟨⟨⟨hcl, hge⟩, lt_of_le_of_lt h2 (hs_lt w hw)⟩, h1, h2⟩
      have hsc : F.startCnt x β w =
          ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
            Set.Ioc w.1 w.2).ncard) := by
        simp only [NodeFamily.startCnt, hA, startCount]
        rw [hset]
      rw [hsc]
      by_cases hc0 : ((((Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ∩ Set.Ici (-A0)) ∩ Set.Iio y0) ∩
            Set.Ioc w.1 w.2).ncard) = 0
      · rw [hc0]; simp
      · obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hc0
        obtain ⟨⟨⟨hcl, _⟩, _⟩, h1, h2⟩ := hy
        have hcnt := hcntpos w y hcl h1 h2
        have hpz : F.pprof w.2 = 0 := by
          have := hnohit w hw
          have h0 := F.pprof_nonneg w.2
          by_contra hne
          exact this ⟨lt_of_le_of_ne h0 (Ne.symm hne), hcnt⟩
        have hprof : F.profile w.2 = F.zprof w.2 := by unfold NodeFamily.profile; rw [hpz]; ring
        rw [hprof]
        push_cast
        ring
    rw [hsums, hsumt, hcS] at hsplit
    have hsB_cast : ((sumBefore F.J ((F.datumAt n x β).wins.zip (F.datumAt n x β).startCnts) : ℕ) : ℤ) =
        (s.map fun w => ((F.startCnt x β w * (F.J + 1 - (F.zprof w.2).toNat) : ℕ) : ℤ)).sum := by
      rw [hsumB, Nat.cast_list_sum, List.map_map]
      rfl
    have hN : capWin (Conf.ofFamily F n) F.J p a = F.startLowCnt x β * (F.J + 1) +
        sumBefore F.J ((F.datumAt n x β).wins.zip (F.datumAt n x β).startCnts) := by
      have : (capWin (Conf.ofFamily F n) F.J p a : ℤ) = ((F.startLowCnt x β * (F.J + 1) +
          sumBefore F.J ((F.datumAt n x β).wins.zip (F.datumAt n x β).startCnts) : ℕ) : ℤ) := by
        push_cast
        rw [hsB_cast, ← hlow]
        simp only [Nat.cast_zero, zero_mul, add_zero] at hsplit ⊢
        linarith
      exact_mod_cast this
    have hprofS : F.profile y0 = F.zprof wS.2 - F.pprof wS.2 :=
      F.profile_eq_of_mem_windowEnds hwS hw1 hw2
    have hord_eq : (Conf.ofFamily F n).ord a = F.zprof wS.2 - F.pprof wS.2 := hy0prof.symm.trans hprofS
    have he : F.zprof wS.2 - F.pprof wS.2 < 0 := by rw [← hord_eq]; exact hord
    have hpo : (Conf.ofFamily F n).poleOrd a = (-(F.zprof wS.2 - F.pprof wS.2)).toNat := by
      unfold Conf.poleOrd; rw [hord_eq]
    rw [hcapFam]
    unfold capN
    rw [hhit]
    dsimp only
    rw [if_pos he]
    unfold capConf
    rw [hpo, hN]
    rfl
  · have hcap : capFam F n p r = 0 := by unfold capFam; rw [dif_neg hex]
    rw [hcap]
    unfold capN
    cases hh : hitNet (F.datumAt n x β).wins with
    | none => rfl
    | some e =>
      dsimp only
      by_cases he : e < 0
      · exfalso
        obtain ⟨w, hw, hpw, hcw, rfl⟩ := hitNet_spec hh
        have hw' : w ∈ F.windowEnds.map (fun w => F.win n x β w.1 w.2) := hw
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw'
        have hcnt : 0 < (Cls F.reflection β x ∩ Set.Ioc w0.1 w0.2).ncard := hcw
        obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hcnt.ne'
        obtain ⟨hycls, hy1, hy2⟩ := hy
        have hycl := (hCls y).mp hycls
        obtain ⟨j, rfl, hj⟩ := node_cast r hycl
        have hprof := F.profile_eq_of_mem_windowEnds hw0 hy1 hy2
        have hneg : F.profile ((j : ℚ) / n) < 0 := by rw [hprof]; exact he
        have hsup : ((j : ℚ) / n) ∈ F.support := by
          by_contra hns
          have := profile_eq_zero_of_notMem F hns
          omega
        apply hex
        refine ⟨-j, (Conf.mem_cls_ofFamily_iff F hn hp r j).mpr ⟨hsup, hycl⟩, ?_⟩
        rw [Conf.ord_ofFamily, neg_neg]
        exact hneg
      · rw [if_neg he]

lemma minorRel_of_zero {h : ℕ} {ι : Type*} (a : ι → ℤ) (H : Matrix (Fin h) (Fin h) K)
    (hz : ∀ j, 0 < j → ∀ f g : Fin j → Fin h, (H.submatrix f g).det = 0) : MinorRel v a H := by
  intro j f g
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · right
    exact ⟨∅, by simp, by simp, by simp [Matrix.det_isEmpty]⟩
  · left
    exact hz j hj f g

/-- **Row L3 (C32), proved on the real class matrix.**  `F` a one-sided node family, `p` a prime in the bulk
regime of the class `r/n` (`Bulk`, `v` is `v_p` on `ℤ`), integral constants `Ω` and coefficients, and the guard
of L3 (one pole slot; the start and the dead flag are not needed for the rank relation).  Then the class
matrix `F.classMatΩ` satisfies the rung relation with the L3 list: the first `cap` rungs `e + 2i` of the base
row, then zeros, `cap = capFam F n p r` the window cap of [F1] Prop 3.3. -/
theorem ur_L3_cap (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (Ω : ℤ → ℕ → K) (h : ℕ) (hg : guardL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsCap F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) (capFam F n p r) h)
      (F.classMatΩ n p r Ω h) := by
  set d := F.datum n ((p : ℚ) / n) ((r : ℚ) / n) with hd
  by_cases hex : ∃ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).ord a < 0
  · set a := hex.choose with ha
    have hsp : a ∈ (Conf.ofFamily F n).cls p (-r) ∧ (Conf.ofFamily F n).ord a < 0 := hex.choose_spec
    have hL : L3Hyp v (Conf.ofFamily F n) p (-r) a :=
      ⟨hB, hP, hsp.1, hsp.2, fun b hb hne => by
        by_contra hlt
        exact hne (single_pole F hF hn hp r hg.2.1 ⟨hb, by omega⟩ hsp)⟩
    have hcap : capFam F n p r = capConf (Conf.ofFamily F n) F.J p a := by
      unfold capFam
      rw [dif_pos hex]
    have hlev : d.level = (Conf.ofFamily F n).netC p (-r) - F.J := by
      have hJ : d.J = F.J := by simp [hd, NodeFamily.datum, NodeFamily.datumAt]
      unfold NodeDatum.level
      rw [hJ, netC_ofFamily F hF hn hp r]
    have hdim : (Conf.ofFamily F n).poleOrd a ≤ d.dim := by
      have := rank_le_dim F hF hn hp r
      rwa [sum_poleOrd_single hL] at this
    have hcL : capFam F n p r ≤ (Conf.ofFamily F n).poleOrd a := by
      rw [hcap]; exact min_le_left _ _
    have hlist : min (capFam F n p r) (listLen F d h) = min (capConf (Conf.ofFamily F n) F.J p a) h := by
      rw [← hcap]
      unfold listLen
      split_ifs <;> omega
    have hN : min h ((Conf.ofFamily F n).poleOrd a) ≤ (rungsCap F d (capFam F n p r) h).length := by
      rw [rungsCap_length]
      unfold listLen tailLen
      split_ifs <;> omega
    have key := ur_L3_conf (J := F.J) hL hΩ hc h (rungsCap F d (capFam F n p r) h).length hN
    unfold RungRel
    have hfun : (fun i : Fin (rungsCap F d (capFam F n p r) h).length =>
          (rungsCap F d (capFam F n p r) h).get i)
        = fun i : Fin (rungsCap F d (capFam F n p r) h).length =>
          cappedRung (fun i : ℕ => ((Conf.ofFamily F n).netC p (-r) - F.J) + 2 * (i : ℤ))
            (min (capConf (Conf.ofFamily F n) F.J p a) h) i := by
      funext i
      rw [List.get_eq_getElem, rungsCap_getElem F d _ h hF i i.2, hlist, hlev]
    rw [hfun]
    exact key
  · push Not at hex
    refine minorRel_of_zero _ _ fun j hj f g => ?_
    refine classHankel_det_eq_zero (Conf.ofFamily F n) F.J Ω (F.coefZ n K) p (-r) ?_ f g
    have : ∑ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).poleOrd a = 0 :=
      Finset.sum_eq_zero fun b hb => by
        unfold Conf.poleOrd
        have := hex b hb
        omega
    omega

/-- **Row L3 (C32), proved on the real class matrix, stated at the row of the local table.**  `F` a one-sided
started node family, `p` a prime in the bulk regime of the class `r/n`, integral constants `Ω` and
coefficients, and the guard of L3 (a start, one pole slot, not dead).  Then the class matrix satisfies the
rung relation with `rungsL3 F δ(C) h`: the first `capN δ(C)` rungs `e + 2i` of the base row, then zeros, with
the cap read from the local datum (`capN`), the window cap of [F1] Prop 3.3 (`capN_datum`). -/
theorem ur_L3 (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (Ω : ℤ → ℕ → K) (h : ℕ) (hg : guardL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.classMatΩ n p r Ω h) := by
  obtain ⟨A0, hA⟩ := Option.isSome_iff_exists.mp hg.1
  have hcap : capN (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) = capFam F n p r :=
    capN_datum F hF hn hp r hA hg.2.1
  unfold rungsL3 capL3
  rw [if_neg (by simp [hF]), hcap]
  exact ur_L3_cap F hF hn hp r Ω h hg hB hP hΩ hc

end Final

end CatalanCore.Uniform.Content.Generic.UR
