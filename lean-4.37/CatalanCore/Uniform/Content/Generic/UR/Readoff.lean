module

public import CatalanCore.Uniform.Content.Generic.UR.Rungs
public import CatalanCore.Uniform.Content.Generic.UR.WF
public import CatalanCore.Uniform.Content.Generic.UR.Decomp
public import CatalanCore.Uniform.Content.Generic.UR.InfForm
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFold
public import CatalanCore.Uniform.Content.Generic.UR.RowL1
public import CatalanCore.Uniform.Content.Generic.UR.RowL3
public import CatalanCore.Uniform.Content.Generic.UR.RowL3ReflFold
public import CatalanCore.Uniform.Content.Generic.UR.RowL2Fold
public import CatalanCore.Uniform.Content.Generic.UR.RowL4
public import CatalanCore.Uniform.Content.Generic.UR.RowL5
public import CatalanCore.Uniform.Content.Generic.UR.RowL9
public import CatalanCore.Uniform.Content.Generic.UR.RowL9Polar
public import CatalanCore.Uniform.Content.Generic.UR.Normaliser
public import CatalanCore.Uniform.Content.Generic.UR.Representations
public import CatalanCore.Uniform.Content.Generic.UR.RepresentationsRefl

@[expose] public section

/-!
# Theorem UR (ledger C01): the universal read-off, per prime

`universal_readoff`: for a node family `F` at scale `n`, a prime `p` in the bulk range of the family (`p² >`
positions and windows, `2 < p`) that is not special (the coefficients `z^j χ(j)` are `p`-integral), and
pole constants `Ω` integral, the valuation of the determinant of the Gram matrix of the full form
`ℒ_𝒫 + ℒ_∞` (`ℒ_∞` of the family's own kind) is at least the ladder `S(c − 1) + (H − N(c − 1)) c` of the pooled
read-off rungs, `c` the cut.

* the classes of the sector (`classLabels`): `−ρ`, `ρ < p`, one-sided; the ramified class `0` and the y-classes
  `r ≤ (p − 1)/2`, reflected;
* each class's rung list is `classRungs`: the first applicable entry of the table `URTable` (`UREntry`: a
  guard on `(kind, F, δ(C))`, the rungs, and the row theorem itself as the field `sound`), read from `δ(C)` alone
  (`F.rdatum`: the datum of the fold for a reflected family); order of `reader.py`: L5, L4, L3, (L2), L1;
* `∞` has its own table `URInfTable` (`InfEntry`); only the kind `decaying` (`ℒ_∞ = 0`) is proved so far;
* the pooling and the ladder are `RungRel.pooled` and WF's `det_ge_ladder` (`pooled_ladder_val`);
* `universal_readoff_content` adds the normaliser (`padicValRat_normNum`); `universal_readoff_max` the maximum
  over representations (`UR/Representations`).

The density/integration (UR steps 8-9) is the separate density theorem written against this statement.
-/

namespace CatalanCore.Uniform.Content.Generic.UR
open Finset

/-! ### Class kinds, the reading datum and the class matrices of a sector -/

inductive ClassKind
  | plain
  | refl
  | ram
  deriving DecidableEq

/-- The kind of the class with label `r`. -/
def classKind (F : NodeFamily) (r : ℤ) : ClassKind :=
  if F.reflection = true then (if r = 0 then .ram else .refl) else .plain

lemma classKind_eq_plain_iff (F : NodeFamily) (r : ℤ) : classKind F r = .plain ↔ F.reflection = false := by
  unfold classKind
  cases hF : F.reflection
  · simp
  · by_cases hr : r = 0 <;> simp [hr]

/-- The datum read by the table: that of the fold for a reflected family. -/
noncomputable def NodeFamily.rdatum (F : NodeFamily) (n p : ℕ) (r : ℤ) : NodeDatum :=
  (if F.reflection = true then F.fold else F).datum n ((p : ℚ) / n) ((r : ℚ) / n)

lemma rdatum_plain {F : NodeFamily} (hF : F.reflection = false) (n p : ℕ) (r : ℤ) :
    F.rdatum n p r = F.datum n ((p : ℚ) / n) ((r : ℚ) / n) := by
  simp [NodeFamily.rdatum, hF]

lemma rdatum_refl {F : NodeFamily} (hF : F.reflection = true) (n p : ℕ) (r : ℤ) :
    F.rdatum n p r = F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n) := by
  simp [NodeFamily.rdatum, hF]

/-- The family with the character values multiplied by `a` (`a` for the shift of `chiShift`). -/
def NodeFamily.chiScale (F : NodeFamily) (a : ℚ) : NodeFamily :=
  { F with character := F.character.map fun c => { c with value := fun i => a * c.value i } }

@[simp] lemma chiScale_reflection (F : NodeFamily) (a : ℚ) : (F.chiScale a).reflection = F.reflection := rfl

lemma chiScale_L2Case (F : NodeFamily) (a : ℚ) : (F.chiScale a).L2Case ↔ F.L2Case := by
  unfold NodeFamily.L2Case NodeFamily.chiScale
  cases F.character <;> simp

lemma guardL2_chiScale (F : NodeFamily) (a : ℚ) (d : NodeDatum) :
    guardL2 (F.chiScale a) d ↔ guardL2 F d := by
  unfold guardL2
  rw [chiScale_reflection, chiScale_L2Case]

lemma datumAt_chiScale_shape (F : NodeFamily) (a : ℚ) (n : ℕ) (x b : ℚ) :
    ((F.chiScale a).datumAt n x b).shape = (F.datumAt n x b).shape := by
  unfold NodeFamily.datumAt NodeDatum.shape
  simp only [List.map_map]
  rfl

lemma datum_chiScale_shape (F : NodeFamily) (a : ℚ) (n : ℕ) (x b : ℚ) :
    ((F.chiScale a).datum n x b).shape = (F.datum n x b).shape :=
  datumAt_chiScale_shape F a n x _

lemma rdatum_chiScale_shape (F : NodeFamily) (a : ℚ) (n p : ℕ) (r : ℤ) :
    ((F.chiScale a).rdatum n p r).shape = (F.rdatum n p r).shape := by
  by_cases hF : F.reflection = true
  · unfold NodeFamily.rdatum
    simp only [chiScale_reflection, hF, ↓reduceIte]
    exact datum_chiScale_shape F.fold a n _ _
  · unfold NodeFamily.rdatum
    simp only [chiScale_reflection, hF, ↓reduceIte]
    exact datum_chiScale_shape F a n _ _

lemma inv_aux {α : Sort*} (g : NodeFamily → NodeDatum → α) (hs : ∀ G d, g G d.shape = g G d)
    (hf : ∀ G a d, g (G.chiScale a) d = g G d) (F : NodeFamily) (a : ℚ) (d d' : NodeDatum)
    (h' : d'.shape = d.shape) : g (F.chiScale a) d' = g F d := by
  rw [← hs (F.chiScale a) d', h', hf, hs]

/-- The labels of the classes of the sector: `−ρ`, `ρ ∈ [0, p)` (one-sided), or `0 ≤ r ≤ (p−1)/2`
(reflected: the ramified class `0` and the y-classes `±r`). -/
def classLabels (F : NodeFamily) (p : ℕ) : Finset ℤ :=
  if F.reflection = true then Finset.Icc 0 (((p : ℤ) - 1) / 2) else (labels p).image (fun ρ => -ρ)

/-- The class matrix of the sector at the label `r`. -/
noncomputable def NodeFamily.sectorMat (F : NodeFamily) (n p : ℕ) (r : ℤ) {K : Type*} [Field K]
    (Ω : ℤ → ℕ → K) (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  if F.reflection = true then (if r = 0 then F.reflMatRam n p Ω h else F.reflMat n p r Ω h)
  else F.classMatΩ n p r Ω h

/-- The hypotheses of the class: the bulk regime, and the range of the label. -/
def ClassHyp {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (F : NodeFamily) (n p : ℕ)
    (r : ℤ) : Prop :=
  if F.reflection = true then
    (if r = 0 then Bulk v (Conf.ofFamilyRefl F n) p 0
     else 0 < r ∧ 2 * r < (p : ℤ) ∧ Bulk v (Conf.ofFamilyRefl F n) p r ∧
       Bulk v (Conf.ofFamilyRefl F n) p (-r))
  else Bulk v (Conf.ofFamily F n) p (-r)

/-! ### Table entries: a guard, a rung list, and the row theorem as a field -/

/-- One row of the local table with its proof. -/
structure UREntry {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) where
  guard : ClassKind → NodeFamily → ℕ → ℕ → NodeDatum → Prop
  rungs : ClassKind → NodeFamily → ℕ → ℕ → NodeDatum → ℕ → List ℤ
  sound : ∀ (F : NodeFamily) {n p : ℕ}, 0 < n → p.Prime → PAdicVal v p → ∀ (r : ℤ) (Ω : ℤ → ℕ → K)
    (h : ℕ), (∀ a s, 0 ≤ v (Ω a s)) → (∀ k, 0 ≤ v (F.coefZ n K k)) → ClassHyp v F n p r →
    guard (classKind F r) F n p (F.rdatum n p r) →
    RungRel v (rungs (classKind F r) F n p (F.rdatum n p r) h) (F.sectorMat n p r Ω h)
  /-- the row reads no coefficient: guard and rungs are unchanged by scaling the character values and by
  forgetting the coefficient sums of the datum -/
  inv : ∀ (k : ClassKind) (F : NodeFamily) (a : ℚ) (n p : ℕ) (d d' : NodeDatum),
    d'.shape = d.shape → (guard k (F.chiScale a) n p d' ↔ guard k F n p d) ∧
      ∀ h, rungs k (F.chiScale a) n p d' h = rungs k F n p d h

section Entries

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

lemma datum_J (F : NodeFamily) (n : ℕ) (x b : ℚ) : (F.datum n x b).J = F.J := by
  simp [NodeFamily.datum, NodeFamily.datumAt]

/-- The length of the ramified list. -/
def ramLen (F : NodeFamily) (d : NodeDatum) (h : ℕ) : ℕ :=
  if F.truncateAtDim then min h (((-(F.centerOrder.getD 0)).toNat + 1) / 2 + d.dim) else h

/-- The rungs of L1 for every kind of class. -/
def rungsL1U (k : ClassKind) (F : NodeFamily) (d : NodeDatum) (h : ℕ) : List ℤ :=
  match k with
  | .ram => lin4 (F.centerOrder.getD 0 + 2 * d.netOrder - F.J) (ramLen F d h)
  | _ => rungsL1 F d h

theorem entryL1_sound : ∀ (F : NodeFamily) {n p : ℕ}, 0 < n → p.Prime → PAdicVal v p → ∀ (r : ℤ)
    (Ω : ℤ → ℕ → K) (h : ℕ), (∀ a s, 0 ≤ v (Ω a s)) → (∀ k, 0 ≤ v (F.coefZ n K k)) →
    ClassHyp v F n p r → True →
    RungRel v (rungsL1U (classKind F r) F (F.rdatum n p r) h) (F.sectorMat n p r Ω h) := by
  intro F n p hn hp hpv r Ω h hΩ hc hCH _
  by_cases hF : F.reflection = true
  · by_cases hr : r = 0
    · subst hr
      have hB : Bulk v (Conf.ofFamilyRefl F n) p 0 := by simpa [ClassHyp, hF] using hCH
      have hk : classKind F 0 = .ram := by simp [classKind, hF]
      have hpo : (Conf.ofFamilyRefl F.fold n).poleOrd 0 = (-(F.centerOrder.getD 0)).toNat := by
        simp [Conf.poleOrd, Conf.ofFamilyRefl]
      rw [hk, rdatum_refl hF]
      simp only [rungsL1U, NodeFamily.sectorMat, hF, if_true]
      by_cases ht : F.truncateAtDim = true
      · have := ur_L1_ramified_trunc_fold F hF hn hp.pos Ω h hB hΩ hc
        simpa [ramLen, NodeFamily.ramDim, NodeFamily.n0, ht, hpo] using this
      · have := ur_L1_ramified_fold F hF hn hp.pos Ω h hB hΩ hc
        have ht' : F.truncateAtDim = false := by simpa using ht
        simpa [ramLen, NodeFamily.n0, ht'] using this
    · obtain ⟨hr0, hr2, hB, hB'⟩ : 0 < r ∧ 2 * r < (p : ℤ) ∧ Bulk v (Conf.ofFamilyRefl F n) p r ∧
          Bulk v (Conf.ofFamilyRefl F n) p (-r) := by simpa [ClassHyp, hF, hr] using hCH
      have hk : classKind F r = .refl := by simp [classKind, hF, hr]
      have hnd : ¬ (p : ℤ) ∣ 2 * r := fun hd => by
        have := Int.le_of_dvd (by omega) hd
        omega
      rw [hk, rdatum_refl hF]
      simp only [rungsL1U, NodeFamily.sectorMat, hF, if_true, hr, if_false]
      unfold rungsL1 listLen NodeDatum.level
      rw [datum_J]
      by_cases ht : F.truncateAtDim = true
      · have := ur_L1_refl_trunc F.fold hF F.fold_hpos hn hp.pos r hnd Ω h (bulk_fold F hn hB)
          (bulk_fold F hn hB') hΩ hc
        rw [NodeFamily.reflMat_fold F hn] at this
        simpa [ht] using this
      · have ht' : F.truncateAtDim = false := by simpa using ht
        have := ur_L1_refl_fold F hF hn hp.pos r hnd Ω h hB hB' hΩ hc
        simpa [ht'] using this
  · have hF' : F.reflection = false := by simpa using hF
    have hk : classKind F r = .plain := (classKind_eq_plain_iff F r).2 hF'
    have hB : Bulk v (Conf.ofFamily F n) p (-r) := by simpa [ClassHyp, hF'] using hCH
    rw [hk, rdatum_plain hF']
    simpa [rungsL1U, NodeFamily.sectorMat, hF'] using ur_L1Ω F hF' hn hp.pos r Ω h hB hΩ hc

lemma rungsL1U_shape (k : ClassKind) (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    rungsL1U k F d.shape h = rungsL1U k F d h := by
  cases k <;> simp [rungsL1U, rungsL1_shape, NodeDatum.netOrder_shape, ramLen, NodeDatum.dim_shape]

/-- Row L1: any class. -/
def entryL1 : UREntry v where
  guard := fun _ _ _ _ _ => True
  rungs := fun k F _ _ d h => rungsL1U k F d h
  sound := entryL1_sound v
  inv := fun k F a n p d d' h' => ⟨Iff.rfl, fun h =>
    inv_aux (fun G e => rungsL1U k G e h) (fun G e => rungsL1U_shape k G e h) (fun G a e => rfl)
      F a d d' h'⟩

/-- Row L5: a dead class of a one-sided family with the poles left of the start. -/
def entryL5 : UREntry v where
  guard := fun k F _ _ d => k = .plain ∧ F.PolesLeft ∧ guardL5 F d
  rungs := fun _ F _ _ d h => rungsL5 F d h
  sound := by
    intro F n p hn hp hpv r Ω h hΩ hc hCH hg
    obtain ⟨hk, hPL, hg5⟩ := hg
    have hF : F.reflection = false := (classKind_eq_plain_iff F r).1 hk
    have hB : Bulk v (Conf.ofFamily F n) p (-r) := by simpa [ClassHyp, hF] using hCH
    rw [rdatum_plain hF] at hg5 ⊢
    simpa [NodeFamily.sectorMat, hF] using ur_L5Ω F hF hn hp.pos hpv r Ω h hPL hB hΩ hc hg5

  inv := fun k F a n p d d' h' => ⟨Iff.of_eq (inv_aux (fun G e => k = .plain ∧ G.PolesLeft ∧ guardL5 G e)
      (fun G e => propext (and_congr Iff.rfl (and_congr Iff.rfl (guardL5_shape G e))))
      (fun G a e => rfl) F a d d' h'),
    fun h => inv_aux (fun G e => rungsL5 G e h) (fun G e => rungsL5_shape G e h) (fun G a e => rfl)
      F a d d' h'⟩

/-- Row L4 (frame A): the forced block of a twisted one-sided family. -/
def entryL4 : UREntry v where
  guard := fun k F _ _ d => k = .plain ∧ guardL4 F d
  rungs := fun _ F _ _ d h => rungsL4 F d h
  sound := by
    intro F n p hn hp hpv r Ω h hΩ hc hCH hg
    obtain ⟨hk, hg4⟩ := hg
    have hF : F.reflection = false := (classKind_eq_plain_iff F r).1 hk
    have hB : Bulk v (Conf.ofFamily F n) p (-r) := by simpa [ClassHyp, hF] using hCH
    rw [rdatum_plain hF] at hg4 ⊢
    simpa [NodeFamily.sectorMat, hF] using ur_L4A F hn hp.pos r Ω h hB hpv hΩ hc hg4

  inv := fun k F a n p d d' h' => ⟨Iff.of_eq (inv_aux (fun G e => k = .plain ∧ guardL4 G e)
      (fun G e => propext (and_congr Iff.rfl (guardL4_shape G e))) (fun G a e => rfl) F a d d' h'),
    fun h => inv_aux (fun G e => rungsL4 G e h) (fun G e => rungsL4_shape G e h) (fun G a e => rfl)
      F a d d' h'⟩

/-- Row L2 (reflected parity class, `ur_L2_fold`): the double rungs `e + 1 + 4⌊i/2⌋`, datum read on the
fold, under the full L2 guard (`guardL2`: parity of the level counts and the case conditions). -/
def entryL2 : UREntry v where
  guard := fun k F _ _ d => k = .refl ∧ guardL2 F.fold d
  rungs := fun _ F _ _ d h => rungsL2 F.fold d h
  sound := by
    intro F n p hn hp hpv r Ω h hΩ hc hCH hg
    obtain ⟨hk, hg2⟩ := hg
    have hF : F.reflection = true := by
      by_contra hF; simp [classKind, hF] at hk
    have hr : r ≠ 0 := fun h0 => by simp [classKind, hF, h0] at hk
    obtain ⟨hr0, hr2, hB, hB'⟩ : 0 < r ∧ 2 * r < (p : ℤ) ∧ Bulk v (Conf.ofFamilyRefl F n) p r ∧
        Bulk v (Conf.ofFamilyRefl F n) p (-r) := by simpa [ClassHyp, hF, hr] using hCH
    rw [rdatum_refl hF] at hg2 ⊢
    simpa [NodeFamily.sectorMat, hF, hr] using ur_L2_fold F hn hp hr0 hr2 hg2 Ω h hB hB' hpv hΩ

  inv := fun k F a n p d d' h' => ⟨Iff.of_eq (inv_aux (fun G e => k = .refl ∧ guardL2 G.fold e)
      (fun G e => propext (and_congr Iff.rfl (guardL2_shape G.fold e)))
      (fun G a e => propext (and_congr Iff.rfl (guardL2_chiScale G.fold a e))) F a d d' h'),
    fun h => inv_aux (fun G e => rungsL2 G.fold e h) (fun G e => rungsL2_shape G.fold e h)
      (fun G a e => rfl) F a d d' h'⟩

lemma guardL3_shape_c01 (F : NodeFamily) (d : NodeDatum) : guardL3 F d.shape ↔ guardL3 F d := by
  unfold guardL3
  rw [NodeDatum.poleSlots_shape]
  exact Iff.rfl

lemma baseRungs_chiScale (F : NodeFamily) (a : ℚ) (d : NodeDatum) (h : ℕ) :
    baseRungs (F.chiScale a) d h = baseRungs F d h := by
  unfold baseRungs
  simp only [chiScale_reflection, chiScale_L2Case]
  rfl

lemma rungsL3_chiScale (F : NodeFamily) (a : ℚ) (d : NodeDatum) (h : ℕ) :
    rungsL3 (F.chiScale a) d h = rungsL3 F d h := by
  unfold rungsL3 rungsCap
  rw [baseRungs_chiScale]
  rfl

lemma rungsL3_rowFam_chiScale (G : NodeFamily) (a : ℚ) (e : NodeDatum) (h : ℕ) :
    rungsL3 (G.chiScale a).rowFam e h = rungsL3 G.rowFam e h := by
  by_cases hF : G.reflection = true
  · simp only [NodeFamily.rowFam, chiScale_reflection, hF, ↓reduceIte]
    exact rungsL3_chiScale G.fold a e h
  · simp only [NodeFamily.rowFam, chiScale_reflection, hF, ↓reduceIte]
    exact rungsL3_chiScale G a e h

/-- Row L3 (one-sided and reflected, `ur_L3_row`): a started family, one pole node; the datum of a
reflected family is read on the fold, the cap is `capL3` (`capNRefl` if reflected). -/
def entryL3 : UREntry v where
  guard := fun k F _ _ d => k ≠ .ram ∧ guardL3 F d
  rungs := fun _ F _ _ d h => rungsL3 F.rowFam d h
  sound := by
    intro F n p hn hp hpv r Ω h hΩ hc hCH hg
    obtain ⟨hk, hg3⟩ := hg
    have hrd : F.rdatum n p r = F.rowFam.datum n ((p : ℚ) / n) ((r : ℚ) / n) := by
      unfold NodeFamily.rdatum NodeFamily.rowFam; split_ifs <;> rfl
    rw [hrd] at hg3 ⊢
    by_cases hF : F.reflection = true
    · have hr : r ≠ 0 := fun h0 => hk (by simp [classKind, hF, h0])
      obtain ⟨hr0, hr2, hB, hB'⟩ : 0 < r ∧ 2 * r < (p : ℤ) ∧ Bulk v (Conf.ofFamilyRefl F n) p r ∧
          Bulk v (Conf.ofFamilyRefl F n) p (-r) := by simpa [ClassHyp, hF, hr] using hCH
      have hnd : ¬ (p : ℤ) ∣ 2 * r := fun hd => by
        have := Int.le_of_dvd (by omega) hd
        omega
      have hsec : F.sectorMat n p r Ω h = F.l3Mat n p r Ω h := by
        simp [NodeFamily.sectorMat, NodeFamily.l3Mat, hF, hr]
      rw [hsec]
      exact ur_L3_row F hn hp.pos r Ω h hg3 hpv hΩ hc (fun h' => by simp [hF] at h')
        (fun _ => ⟨hnd, hB, hB'⟩) (fun _ _ _ => ⟨hp, hr0, hr2⟩)
    · have hF' : F.reflection = false := by simpa using hF
      have hB : Bulk v (Conf.ofFamily F n) p (-r) := by simpa [ClassHyp, hF'] using hCH
      have hsec : F.sectorMat n p r Ω h = F.l3Mat n p r Ω h := by
        simp [NodeFamily.sectorMat, NodeFamily.l3Mat, hF']
      rw [hsec]
      exact ur_L3_row F hn hp.pos r Ω h hg3 hpv hΩ hc (fun _ => hB) (fun h' => absurd h' hF)
        (fun h' => absurd h' hF)
  inv := fun k F a n p d d' h' => ⟨Iff.of_eq (inv_aux (fun G e => k ≠ .ram ∧ guardL3 G e)
      (fun G e => propext (and_congr Iff.rfl (guardL3_shape_c01 G e))) (fun G a e => rfl) F a d d' h'),
    fun h => inv_aux (fun G e => rungsL3 G.rowFam e h) (fun G e => rungsL3_shape G.rowFam e h)
      (fun G a e => rungsL3_rowFam_chiScale G a e h) F a d d' h'⟩


end Entries


/-! ### Reading the rungs: the first applicable row -/

section Read
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

open Classical in
/-- **The row selection**: the rungs of the first entry of the table whose guard holds (the schema's
(R2) "first applicable row"; `reader.py` `class_type`: L5, L4, L3, then L1/L2). -/
noncomputable def readRungs :
    List (UREntry v) → ClassKind → NodeFamily → ℕ → ℕ → NodeDatum → ℕ → List ℤ
  | [], _, _, _, _, _, _ => []
  | e :: T, k, F, n, p, d, h =>
    if e.guard k F n p d then e.rungs k F n p d h else readRungs T k F n p d h

/-- A class is covered when some entry's guard holds. -/
def Covered (T : List (UREntry v)) (k : ClassKind) (F : NodeFamily) (n p : ℕ) (d : NodeDatum) : Prop :=
  ∃ e ∈ T, e.guard k F n p d

theorem readRungs_sound (T : List (UREntry v)) (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpv : PAdicVal v p) (r : ℤ) (Ω : ℤ → ℕ → K) (h : ℕ) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) (hCH : ClassHyp v F n p r)
    (hcov : Covered T (classKind F r) F n p (F.rdatum n p r)) :
    RungRel v (readRungs T (classKind F r) F n p (F.rdatum n p r) h) (F.sectorMat n p r Ω h) := by
  classical
  induction T with
  | nil =>
    obtain ⟨e, he, -⟩ := hcov
    simp at he
  | cons e T ih =>
    by_cases hg : e.guard (classKind F r) F n p (F.rdatum n p r)
    · simp only [readRungs, if_pos hg]
      exact e.sound F hn hp hpv r Ω h hΩ hc hCH hg
    · simp only [readRungs, if_neg hg]
      refine ih ?_
      obtain ⟨e', he', hg'⟩ := hcov
      rcases List.mem_cons.1 he' with rfl | hm
      · exact absurd hg' hg
      · exact ⟨e', hm, hg'⟩

end Read

/-! ### The full matrix of the construction and its decomposition into the class matrices -/

section Full
variable {K : Type*} [Field K]

/-- The configuration of the sector. -/
noncomputable def confOf (F : NodeFamily) (n : ℕ) : Conf :=
  if F.reflection = true then Conf.ofFamilyRefl F n else Conf.ofFamily F n

/-- The Gram matrix of a form on the test basis of the sector: `X^i` (one-sided) or `(X²)^i`
(reflected). -/
noncomputable def secGram (F : NodeFamily) (h : ℕ) : PolyForm K →+ Matrix (Fin h) (Fin h) K :=
  if F.reflection = true then
    gramPAdd (fun r : Fin h => ((Polynomial.X : Polynomial K) ^ 2) ^ (r : ℕ))
      (fun s : Fin h => ((Polynomial.X : Polynomial K) ^ 2) ^ (s : ℕ))
  else
    gramPAdd (fun r : Fin h => (Polynomial.X : Polynomial K) ^ (r : ℕ))
      (fun s : Fin h => (Polynomial.X : Polynomial K) ^ (s : ℕ))

lemma cls_period (conf : Conf) (p : ℕ) (ρ : ℤ) : conf.cls p (ρ + p) = conf.cls p ρ := by
  have : (ρ + p) % (p : ℤ) = ρ % p := by
    simpa using Int.add_mul_emod_self (a := ρ) (b := 1) (c := (p : ℤ))
  simp [Conf.cls, this]

lemma classForm_period (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ) :
    classForm conf J Ω c p (ρ + p) = classForm conf J Ω c p ρ := by
  unfold classForm classFormG
  rw [cls_period]

lemma gramG_add (L L' : Germs K →ₗ[K] K) {h : ℕ} (Φ : Fin h → Fin h → Germs K) :
    gramG (L + L') Φ = gramG L Φ + gramG L' Φ := by
  ext r s; simp [gramG]

lemma secGram_cf_plain {F : NodeFamily} (hF : F.reflection = false) (n p : ℕ) (Ω : ℤ → ℕ → K) (h : ℕ)
    (ρ : ℤ) :
    secGram F h (classForm (Conf.ofFamily F n) F.J Ω (F.coefZ n K) p ρ) = F.classMatΩ n p (-ρ) Ω h := by
  ext r s
  simp [secGram, hF, gramPAdd, gram, classForm, PolyForm.ofGerms, NodeFamily.classMatΩ, gramG, monoFam,
    pow_add]

lemma secGram_cf_refl {F : NodeFamily} (hF : F.reflection = true) (n p : ℕ) (Ω : ℤ → ℕ → K) (h : ℕ)
    (ρ : ℤ) :
    secGram F h (classForm (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p ρ) =
      gramG (classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p ρ)
        (qFam (Polynomial.X ^ 2) h) := by
  ext r s
  simp [secGram, hF, gramPAdd, gram, classForm, PolyForm.ofGerms, gramG, qFam, pow_add]

lemma sum_labels_odd {M : Type*} [AddCommMonoid M] (f : ℤ → M) {p m : ℕ} (hp : p = 2 * m + 1)
    (hper : ∀ a, f (a + p) = f a) :
    ∑ ρ ∈ labels p, f ρ = f 0 + ∑ r ∈ Finset.Icc (1 : ℤ) m, (f r + f (-r)) := by
  have hpz : (p : ℤ) = 2 * m + 1 := by exact_mod_cast hp
  have e1 : labels p = Finset.Ico (0 : ℤ) (m + 1) ∪ Finset.Ico ((m : ℤ) + 1) p := by
    unfold labels
    exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have e2 : Finset.Ico (0 : ℤ) (m + 1) = insert 0 (Finset.Icc (1 : ℤ) m) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Ico (0 : ℤ) (m + 1)) (Finset.Ico ((m : ℤ) + 1) p) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [e1, Finset.sum_union hd, e2, Finset.sum_insert (by simp)]
  have h2 : ∑ ρ ∈ Finset.Ico ((m : ℤ) + 1) p, f ρ = ∑ r ∈ Finset.Icc (1 : ℤ) m, f (-r) := by
    refine Finset.sum_nbij' (fun ρ => (p : ℤ) - ρ) (fun r => (p : ℤ) - r) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Ico, Finset.mem_Icc] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_Ico, Finset.mem_Icc] at ha ⊢; omega
    · intro a _; omega
    · intro a _; omega
    · intro a _
      have := hper (-((p : ℤ) - a))
      have e : -((p : ℤ) - a) + p = a := by ring
      rw [e] at this
      exact this
  rw [h2, Finset.sum_add_distrib]
  abel

/-- **The decomposition of the full matrix into the class matrices of the sector** (UR step 1, exact):
for a prime `p` (odd for a reflected family), the Gram matrix of the full form is the sum of the class
matrices over the labels plus the matrix of `ℒ_∞`. -/
theorem secGram_full_eq (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hodd : F.reflection = true → p % 2 = 1) (Ω : ℤ → ℕ → K) (h : ℕ) (inf : PolyForm K) :
    secGram F h (fullForm (confOf F n) F.J Ω (F.coefZ n K) inf) =
      ∑ r ∈ classLabels F p, F.sectorMat n p r Ω h + secGram F h inf := by
  by_cases hF : F.reflection = true
  · have hc : confOf F n = Conf.ofFamilyRefl F n := by simp [confOf, hF]
    rw [hc]
    have hs := decomp_matrix (secGram F h) (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) inf hp
    rw [hs]
    congr 1
    obtain ⟨m, hm⟩ : ∃ m : ℕ, p = 2 * m + 1 := ⟨p / 2, by have := hodd hF; omega⟩
    have hm' : ((p : ℤ) - 1) / 2 = m := by omega
    have e : classLabels F p = insert 0 (Finset.Icc (1 : ℤ) m) := by
      simp only [classLabels, hF, if_true, hm']
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [sum_labels_odd (fun ρ => secGram F h (classForm (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p ρ)) hm
      (fun a => by simp only [classForm_period]), e, Finset.sum_insert (by simp)]
    congr 1
    · rw [secGram_cf_refl hF]; simp [NodeFamily.sectorMat, hF, NodeFamily.reflMatRam]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : r ≠ 0 := by simp at hr; omega
      simp only [NodeFamily.sectorMat, hF, if_true, hr1, if_false, NodeFamily.reflMat]
      rw [secGram_cf_refl hF, secGram_cf_refl hF, gramG_add]
  · have hF' : F.reflection = false := by simpa using hF
    have hc : confOf F n = Conf.ofFamily F n := by simp [confOf, hF]
    rw [hc, decomp_matrix (secGram F h) _ F.J Ω (F.coefZ n K) inf hp]
    congr 1
    have e : classLabels F p = (labels p).image (fun ρ => -ρ) := by simp [classLabels, hF]
    rw [e, Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [secGram_cf_plain hF']
    simp [NodeFamily.sectorMat, hF']

end Full

section PoolCounts

lemma fin_sum_get_c01 {M : Type*} [AddCommMonoid M] (l : List ℤ) (f : ℤ → M) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := Fin.sum_univ_succ (n := t.length) (fun i : Fin (t.length + 1) => f ((a :: t).get i))
    simpa [ih, add_comm] using this

lemma rcnt_eq_sum_c01 (l : List ℤ) (v : ℤ) :
    rcnt l v = (l.map fun r => if r ≤ v then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a ≤ v
    · simp [rcnt, List.filter_cons, h] at ih ⊢
      omega
    · simp [rcnt, List.filter_cons, h] at ih ⊢
      omega

lemma rsum_eq_sum_c01 (l : List ℤ) (v : ℤ) :
    rsum l v = (l.map fun r => if r ≤ v then r else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a ≤ v
    · simp [rsum, List.filter_cons, h] at ih ⊢
      omega
    · simp [rsum, List.filter_cons, h] at ih ⊢
      omega

variable {s : Type*} [DecidableEq s]

/-- The pooled support: all rung indices of the classes in `u`. -/
def poolSup (l : s → List ℤ) (u : Finset s) : Finset (RungIdx l) :=
  u.sigma fun t => (Finset.univ : Finset (Fin (l t).length))

lemma mem_poolSup (l : s → List ℤ) (u : Finset s) (x : RungIdx l) :
    x ∈ poolSup l u ↔ x.1 ∈ u := by
  simp [poolSup]

/-- **`N(v)` of the pooled list is the sum of the class counts.** -/
theorem cntLE_pool (l : s → List ℤ) (u : Finset s) (v : ℤ) :
    cntLE (RungIdx.rung l) (poolSup l u) v = ∑ t ∈ u, rcnt (l t) v := by
  unfold cntLE poolSup
  rw [Finset.card_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [rcnt_eq_sum_c01, ← fin_sum_get_c01]
  rfl

/-- **`S(v)` of the pooled list is the sum of the class sums.** -/
theorem sumLE_pool (l : s → List ℤ) (u : Finset s) (v : ℤ) :
    sumLE (RungIdx.rung l) (poolSup l u) v = ∑ t ∈ u, rsum (l t) v := by
  unfold sumLE poolSup
  rw [Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [rsum_eq_sum_c01, ← fin_sum_get_c01]
  rfl

end PoolCounts

section Ladder
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {s : Type*} [DecidableEq s]

/-- **The local–global ladder in closed counts** (UR steps 2 and R3). -/
theorem pooled_ladder_val {h : ℕ} (l : s → List ℤ) (H : s → Matrix (Fin h) (Fin h) K) (u : Finset s)
    (hrel : ∀ t ∈ u, RungRel v (l t) (H t)) (c : ℤ)
    (hc1 : ∑ t ∈ u, rcnt (l t) (c - 1) < h) (hc2 : h ≤ ∑ t ∈ u, rcnt (l t) c) :
    (((∑ t ∈ u, rsum (l t) (c - 1)) + ((h : ℤ) - ((∑ t ∈ u, rcnt (l t) (c - 1) : ℕ) : ℤ)) * c : ℤ) :
      WithTop ℤ) ≤ v (∑ t ∈ u, H t).det := by
  have hP := RungRel.pooled l H u hrel
  have hcut : IsCut (RungIdx.rung l) (poolSup l u) (Fintype.card (Fin h)) c := by
    refine ⟨?_, fun w hw => ?_⟩
    · rw [cntLE_pool]; simpa using hc2
    · have hm : cntLE (RungIdx.rung l) (poolSup l u) w ≤ cntLE (RungIdx.rung l) (poolSup l u) (c - 1) := by
        unfold cntLE
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, le_trans hx.2 (by omega)⟩
      have := cntLE_pool l u (c - 1)
      have hh : Fintype.card (Fin h) = h := Fintype.card_fin h
      omega
  have := det_ge_ladder (RungIdx.rung l) (poolSup l u)
    (hP.weaken fun x hx => (mem_poolSup l u x).2 hx) hcut
  unfold ladderVal at this
  rw [sumLE_pool, cntLE_pool] at this
  simpa using this

end Ladder

/-! ### The integers and rationals of a `p`-adic valuation -/

section PAdic
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {p : ℕ}


lemma v_natAbs (hpv : PAdicVal v p) (z : ℤ) (hz : z ≠ 0) :
    v (z : K) = ((multiplicity p z.natAbs : ℕ) : WithTop ℤ) := by
  have h0 : 0 < z.natAbs := Int.natAbs_pos.2 hz
  have h1 := hpv.nat z.natAbs h0
  rcases Int.natAbs_eq z with h | h
  · have e : (z : K) = (z.natAbs : K) := by
      have := congrArg (fun w : ℤ => (w : K)) h
      simpa using this
    rw [e]; exact h1
  · have e : (z : K) = -(z.natAbs : K) := by
      have := congrArg (fun w : ℤ => (w : K)) h
      simpa using this
    rw [e, AddValuation.map_neg]; exact h1

lemma v_ratCast (hpv : PAdicVal v p) (q : ℚ) (hq : q ≠ 0) :
    v (q : K) = ((padicValRat p q : ℤ) : WithTop ℤ) := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  rw [Rat.cast_def, AddValuation.map_div, v_natAbs hpv _ hnum, hpv.nat q.den q.den_pos]
  unfold padicValRat padicValInt
  rw [sub_eq_add_neg, ← WithTop.coe_natCast, ← WithTop.coe_natCast]
  rfl

end PAdic

/-! ### The bulk range (the paper's `p² > L n`) and `Bulk` -/

section Range
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {p : ℕ}

/-- **The bulk range of a configuration**: the positions of the points differ by less than `p²` and every
window is shorter than `p²` ([F1] §1: `p² > L n`; the complement is C04's small primes). -/
def ConfRange (conf : Conf) (p : ℕ) : Prop :=
  (∀ a ∈ conf.pts, ∀ b ∈ conf.pts, (a - b).natAbs < p ^ 2) ∧ ∀ a ∈ conf.pts, conf.win a < p ^ 2

/-- The bulk range of the family at scale `n`: that of its configuration (positions `±j`, `j/n` in the
support; windows `k₀ − 1 − a`). -/
def NodeFamily.BulkRange (F : NodeFamily) (n p : ℕ) : Prop := ConfRange (confOf F n) p ∧ F.J + 2 < p

theorem bulk_of_range (hp : p.Prime) (hpv : PAdicVal v p) {conf : Conf} (hr : ConfRange conf p)
    (ρ : ℤ) : Bulk v conf p ρ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd : ∀ a b : ℤ, a % (p : ℤ) = b % (p : ℤ) → (p : ℤ) ∣ a - b :=
    fun a b hab => (Int.ModEq.dvd (show b ≡ a [ZMOD (p : ℤ)] from hab.symm))
  refine ⟨fun m => hpv.int_nonneg m, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases h0 : a - b = 0
    · rw [h0]; simp
    · rw [v_natAbs hpv _ h0]
      have hd' : p ∣ (a - b).natAbs := Int.natCast_dvd.mp (hdvd a b hab)
      have : 1 ≤ multiplicity p (a - b).natAbs :=
        one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.2 h0) hd'
      exact_mod_cast this
  · intro a ha b hb hne
    obtain ⟨hapts, hamod⟩ := Conf.mem_cls.mp ha
    obtain ⟨hbpts, hbmod⟩ := Conf.mem_cls.mp hb
    have h0 : a - b ≠ 0 := fun h => hne (by omega)
    have hn0 : (a - b).natAbs ≠ 0 := Int.natAbs_ne_zero.2 h0
    rw [v_natAbs hpv _ h0]
    have hd' : p ∣ (a - b).natAbs := Int.natCast_dvd.mp (hdvd a b (by rw [hamod, hbmod]))
    have h1 : 1 ≤ multiplicity p (a - b).natAbs := one_le_multiplicity_of_dvd hn0 hd'
    have h2 : multiplicity p (a - b).natAbs < 2 := by
      by_contra hcon
      have h3 := (Nat.pow_dvd_iff_le_multiplicity (k := 2) hp.ne_one hn0).2 (by omega)
      have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h3
      have h5 := hr.1 a hapts b hbpts
      omega
    have h6 : multiplicity p (a - b).natAbs = 1 := by omega
    rw [h6]; rfl
  · intro a ha b hb hbn
    obtain ⟨hapts, hamod⟩ := Conf.mem_cls.mp ha
    have h0 : a - b ≠ 0 := fun h => hbn (Conf.mem_cls.mpr ⟨hb, by
      have : a = b := by omega
      rw [← this]; exact hamod⟩)
    rw [v_natAbs hpv _ h0]
    have hnd : ¬ p ∣ (a - b).natAbs := by
      intro hd
      have hd2 : (p : ℤ) ∣ a - b := Int.natCast_dvd.mpr hd
      have hmod : b ≡ a [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.2 hd2
      exact hbn (Conf.mem_cls.mpr ⟨hb, by rw [show b % (p : ℤ) = a % (p : ℤ) from hmod]; exact hamod⟩)
    rw [multiplicity_eq_zero_of_not_dvd hnd]; rfl
  · intro a ha i hi1 hiw
    obtain ⟨hapts, -⟩ := Conf.mem_cls.mp ha
    have hlt : i < p ^ 2 := lt_of_le_of_lt hiw (hr.2 a hapts)
    have h0 : ((i : ℤ)) ≠ 0 := by omega
    rw [v_natAbs hpv _ h0, Int.natAbs_natCast]
    have h2 : multiplicity p i < 2 := by
      by_contra hcon
      have h3 := (Nat.pow_dvd_iff_le_multiplicity (k := 2) hp.ne_one (by omega : i ≠ 0)).2 (by omega)
      have h4 := Nat.le_of_dvd (by omega) h3
      omega
    have : multiplicity p i ≤ 1 := by omega
    exact_mod_cast this

/-- **`ClassHyp` of every label from the bulk range** (and the label range of a reflected family). -/
theorem classHyp_of_range (F : NodeFamily) {n p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {v : AddValuation K (WithTop ℤ)} (hpv : PAdicVal v p) (hr : F.BulkRange n p) {r : ℤ}
    (hrl : r ∈ classLabels F p) : ClassHyp v F n p r := by
  by_cases hF : F.reflection = true
  · have hc : confOf F n = Conf.ofFamilyRefl F n := by simp [confOf, hF]
    have hr' : ConfRange (Conf.ofFamilyRefl F n) p := by
      have := hr.1; rwa [hc] at this
    have hrl' : 0 ≤ r ∧ r ≤ ((p : ℤ) - 1) / 2 := by
      simpa [classLabels, hF] using hrl
    unfold ClassHyp
    rw [if_pos hF]
    by_cases h0 : r = 0
    · rw [if_pos h0]; exact bulk_of_range hp hpv hr' 0
    · rw [if_neg h0]
      exact ⟨by omega, by omega, bulk_of_range hp hpv hr' r, bulk_of_range hp hpv hr' (-r)⟩
  · have hF' : F.reflection = false := by simpa using hF
    have hc : confOf F n = Conf.ofFamily F n := by simp [confOf, hF]
    have hr' : ConfRange (Conf.ofFamily F n) p := by
      have := hr.1; rwa [hc] at this
    unfold ClassHyp
    rw [if_neg hF]
    exact bulk_of_range hp hpv hr' _

end Range

/-! ### The special primes: the coefficients are `p`-integral off them -/

section Special
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {p : ℕ}

/-- numerator times denominator (`1` for `0`). -/
def nzq (q : ℚ) : ℕ := if q = 0 then 1 else q.num.natAbs * q.den

/-- The twist value of the family (`1` if none or symbolic). -/
def NodeFamily.zval (F : NodeFamily) : ℚ := (F.twist.bind Coef.val?).getD 1

/-- **The special primes of the family** (the twist places `0` and `∞`, C48's domain; the form of
`RatDesc.excluded`): `p` divides a numerator or denominator of the twist value, or the character has
modulus `0` (not a character).  The character values are NOT excluded: they enter as the shift
`chiShift`. -/
def NodeFamily.Special (F : NodeFamily) (p : ℕ) : Prop :=
  p ∣ nzq F.zval ∨ ∃ c, F.character = some c ∧ c.modulus = 0

/-- The character values are `p`-integral. -/
def NodeFamily.ChiInt (F : NodeFamily) (p : ℕ) : Prop :=
  ∀ c, F.character = some c → ∀ i, i < c.modulus → c.value i = 0 ∨ 0 ≤ padicValRat p (c.value i)

/-- The coefficients are `p`-integral: not special, and integral character values. -/
def NodeFamily.CoefInt (F : NodeFamily) (p : ℕ) : Prop := ¬ F.Special p ∧ F.ChiInt p

/-- The shift: `max_i (−v_p(χ i))₊` (`0` if there is no character or the values are `p`-integral). -/
noncomputable def NodeFamily.chiShift (F : NodeFamily) (p : ℕ) : ℕ :=
  match F.character with
  | some c => (Finset.range c.modulus).sup fun i => (-(padicValRat p (c.value i))).toNat
  | none => 0

lemma pvr_zero_of (hp : p.Prime) {z : ℚ} (hz : z ≠ 0) (hnz : ¬ p ∣ nzq z) :
    padicValRat p z = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ z.num.natAbs := fun h => hnz (by
    unfold nzq; rw [if_neg hz]; exact Dvd.dvd.mul_right h _)
  have hd : ¬ p ∣ z.den := fun h => hnz (by
    unfold nzq; rw [if_neg hz]; exact Dvd.dvd.mul_left h _)
  unfold padicValRat padicValInt
  rw [multiplicity_eq_zero_of_not_dvd hn, multiplicity_eq_zero_of_not_dvd hd]
  rfl

lemma pvr_nonneg_of (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) (hnz : ¬ p ∣ nzq q) :
    0 ≤ padicValRat p q := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hd : ¬ p ∣ q.den := fun h => hnz (by
    unfold nzq; rw [if_neg hq]; exact Dvd.dvd.mul_left h _)
  unfold padicValRat padicValInt
  rw [multiplicity_eq_zero_of_not_dvd hd]
  simp

lemma coef_nonneg_of (hp : p.Prime) (hpv : PAdicVal v p) (A B : ℚ) (hA : A = 0 ∨ padicValRat p A = 0)
    (hB : B = 0 ∨ 0 ≤ padicValRat p B) : 0 ≤ v ((A * B : ℚ) : K) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hq : A * B = 0
  · rw [hq]; simp
  · have hA0 : A ≠ 0 := left_ne_zero_of_mul hq
    have hB0 : B ≠ 0 := right_ne_zero_of_mul hq
    rw [v_ratCast hpv _ hq, padicValRat.mul hA0 hB0]
    rcases hA with h | h
    · exact absurd h hA0
    rcases hB with h' | h'
    · exact absurd h' hB0
    rw [h, zero_add]
    exact_mod_cast h'

/-- **The coefficients are `p`-integral at a non-special prime** (`hc` of the rows). -/
theorem coefZ_nonneg (hp : p.Prime) (hpv : PAdicVal v p) (F : NodeFamily) {n : ℕ} (hn : 0 < n)
    (hci : F.CoefInt p) : ∀ k, 0 ≤ v (F.coefZ n K k) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hns, hχ⟩ := hci
  intro k
  have hz : ¬ p ∣ nzq F.zval := fun h => hns (Or.inl h)
  have hfl : ⌊(n : ℚ) * ((k : ℚ) / n)⌋ = k := by
    have : (n : ℚ) * ((k : ℚ) / n) = (k : ℚ) := by field_simp
    rw [this]; exact Int.floor_intCast k
  unfold NodeFamily.coefZ NodeFamily.coeffAt
  rw [hfl]
  refine coef_nonneg_of hp hpv _ _ ?_ ?_
  · by_cases hA0 : (match F.twist.bind Coef.val? with | some z => z ^ k | none => 1) = 0
    · exact Or.inl hA0
    · refine Or.inr ?_
      rcases hz' : F.twist.bind Coef.val? with _ | z
      · simp
      · simp only [hz'] at hA0 ⊢
        have hzv : F.zval = z := by simp [NodeFamily.zval, hz']
        rw [padicValRat.zpow]
        by_cases hz0 : z = 0
        · subst hz0; simp
        · rw [pvr_zero_of hp hz0 (by rw [← hzv]; exact hz)]; simp
  · by_cases hB0 : (match F.character with
        | some c => c.value ((k % (c.modulus : ℤ)).toNat) | none => 1) = 0
    · exact Or.inl hB0
    · refine Or.inr ?_
      rcases hc' : F.character with _ | c
      · simp
      · simp only [hc'] at hB0 ⊢
        have hmod : c.modulus ≠ 0 := fun h => hns (Or.inr ⟨c, hc', h⟩)
        have hidx : (k % (c.modulus : ℤ)).toNat < c.modulus := by
          have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < c.modulus)
          have := Int.emod_nonneg k (by omega : (c.modulus : ℤ) ≠ 0)
          omega
        rcases hχ c hc' _ hidx with h0 | h0
        · exact absurd h0 hB0
        · exact h0

end Special

/-! ### The point `∞`: its own table of entries -/

section Inf
variable {K : Type*} [Field K]

/-- The zero matrix has the rung relation with the empty list. -/
lemma rungRel_nil_zero (v : AddValuation K (WithTop ℤ)) {h : ℕ} :
    RungRel v ([] : List ℤ) (0 : Matrix (Fin h) (Fin h) K) := by
  intro j f g
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · right
    exact ⟨∅, rfl, fun _ hi => absurd hi (by simp), by simp⟩
  · left
    haveI : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
    simp [Matrix.submatrix_zero, Matrix.det_zero]

/-- Multiplying a matrix by a scalar of nonnegative valuation preserves the rung relation. -/
lemma rungRel_smul {v : AddValuation K (WithTop ℤ)} {m n : Type*} {l : List ℤ} {H : Matrix m n K}
    (hH : RungRel v l H) {s : K} (hs : 0 ≤ v s) : RungRel v l (s • H) := by
  intro j f g
  have hsub : (s • H).submatrix f g = s • H.submatrix f g := by ext i k; simp
  rw [hsub, Matrix.det_smul, Fintype.card_fin]
  rcases hH j f g with h0 | ⟨S, hS, hp, hv⟩
  · exact Or.inl (by rw [h0, mul_zero])
  · refine Or.inr ⟨S, hS, hp, le_trans hv ?_⟩
    rw [AddValuation.map_mul, AddValuation.map_pow]
    exact le_add_of_nonneg_left (nsmul_nonneg hs _)

/-- One row of the table of `ℒ_∞`: a guard on the kind of the family's own `ℒ_∞`, a rung list, and the
theorem for the matrix of `ℒ_∞`.  (The character is handled in `universal_readoff` by scaling the whole
matrix, `ℒ_∞` summand included, by an integral scalar; no field about the character's action on `ℒ_∞` is
needed, since a `p`-integral scalar preserves `RungRel`, `rungRel_smul`.) -/
structure InfEntry (v : AddValuation K (WithTop ℤ)) where
  guard : InfKind K → NodeFamily → ℕ → ℕ → Prop
  rungs : InfKind K → NodeFamily → ℕ → ℕ → ℕ → List ℤ
  sound : ∀ (F : NodeFamily) {n p : ℕ}, 0 < n → p.Prime → 2 < p → PAdicVal v p →
    F.BulkRange n p → F.CoefInt p → ∀ (kind : InfKind K) (Ω : ℤ → ℕ → K) (h : ℕ),
    (∀ a s, 0 ≤ v (Ω a s)) → guard kind F n p →
    RungRel v (rungs kind F n p h) (secGram F h (infForm kind F.J (F.k0 n) (confOf F n)))
  inv : ∀ (kind : InfKind K) (F : NodeFamily) (a : ℚ) (n p : ℕ),
    (guard kind (F.chiScale a) n p ↔ guard kind F n p) ∧
      ∀ h, rungs kind (F.chiScale a) n p h = rungs kind F n p h
  /-- the guard does not read the character: it is the same for `F` and for `F` with any other character -/
  charFree : ∀ (kind : InfKind K) (F : NodeFamily) (c : Option CharData) (n p : ℕ),
    guard kind { F with character := c } n p ↔ guard kind F n p

/-- `ℒ_∞` of kind `decaying` is `0`: no rungs. -/
def infEntryDecaying (v : AddValuation K (WithTop ℤ)) : InfEntry v where
  guard := fun kind _ _ _ => kind = InfKind.decaying
  rungs := fun _ _ _ _ _ => []
  sound := by
    intro F n p _ _ _ _ _ _ kind Ω h _ hg
    subst hg
    rw [infForm_decaying, map_zero]
    exact rungRel_nil_zero v
  inv := fun _ _ _ _ _ => ⟨Iff.rfl, fun _ => rfl⟩
  charFree := fun _ _ _ _ _ => Iff.rfl

/-- **L9 (C37), the point `∞` for a kind with a polynomial part**: `h` rungs at `L9.infRung`, the valuation
bound of the entries of the Gram matrix of `ℒ_∞ = Λ_c ∘ Poly` (`UR/RowL9`: `Poly` is `p`-integral, `Λ_c` has
the scalar and moments of the kind).  The guard reads only the kind's constructor (never the family, its
character, its twist value or `p`). -/
noncomputable def infEntryOf (v : AddValuation K (WithTop ℤ)) (g : InfKind K → Prop) : InfEntry v where
  guard := fun kind _ _ _ => g kind
  rungs := fun kind F n _ h => List.replicate h (L9.infRung v kind F.J (F.k0 n) (confOf F n) h)
  sound := by
    intro F n p _ _ _ hpv _ _ kind Ω h _ _
    exact L9.rungRel_infGram hpv kind F.J (F.k0 n) (confOf F n) F.reflection h
  inv := fun _ _ _ _ _ => ⟨Iff.rfl, fun _ => rfl⟩
  charFree := fun _ _ _ _ _ => Iff.rfl

/-- **L9 (C37), the sharp polar row** ([PC] Lemma B, Corollary P4): a reflected family whose `ℒ_∞` is the
umbral moment kind on the `y`-line (`L9.UmbralY`): `r_p = h − L` rungs at `−1` and `L` at `0`, `L` the number of
`p`-integral rows (`L9.polarL`, from the degrees of `num`, `den`; for `D_N^{w}/D_K`, `h = K − N`, `r_p = wN + h −
J(p−1)/2`).  The guard reads the shape of the family and the kind only; `p > J + 1` is the bulk range. -/
noncomputable def infEntryPolar (v : AddValuation K (WithTop ℤ)) : InfEntry v where
  guard := fun kind F _ _ => F.reflection = true ∧ ∃ μ, kind = InfKind.moments μ ∧ L9.UmbralY K F.J μ
  rungs := fun _ F n p h =>
    List.replicate (h - L9.polarL (K := K) (confOf F n) F.J p h) (-1 : ℤ) ++
      List.replicate (L9.polarL (K := K) (confOf F n) F.J p h) 0
  sound := by
    intro F n p _ hp _ hpv hr _ kind Ω h _ hg
    obtain ⟨hrefl, μ, rfl, hμ⟩ := hg
    have key := L9.rungRel_polar hp hpv (J := F.J) (by have := hr.2; omega) hμ (confOf F n) h
    have e : secGram F h (infForm (InfKind.moments μ) F.J (F.k0 n) (confOf F n)) =
        L9.gramSec true h (Lc μ ∘ₗ (confOf F n).poly) := by
      simp only [secGram, L9.gramSec, hrefl, ite_true]
      rfl
    rw [e]
    exact key
  inv := fun _ _ _ _ _ => ⟨Iff.rfl, fun _ => rfl⟩
  charFree := fun _ _ _ _ _ => Iff.rfl

/-- `ℒ_∞` of kind `twisted z` (Eulerian moments). -/
noncomputable def infEntryTwisted (v : AddValuation K (WithTop ℤ)) : InfEntry v :=
  infEntryOf v fun kind => ∃ z, kind = InfKind.twisted z

/-- `ℒ_∞` of kind `moments μ` (the umbral polynomial part). -/
noncomputable def infEntryMoments (v : AddValuation K (WithTop ℤ)) : InfEntry v :=
  infEntryOf v fun kind => ∃ μ, kind = InfKind.moments μ

/-- `ℒ_∞` of kind `bernoulliTau B` (`z = 1`). -/
noncomputable def infEntryBernoulli (v : AddValuation K (WithTop ℤ)) : InfEntry v :=
  infEntryOf v fun kind => ∃ B, kind = InfKind.bernoulliTau B

/-- **h-stability of the `∞` entries, below the rungs** (density chain): for a level `w` below the rung
`L9.infRung` of the entry, `rcnt` of its rungs is `0`, for every `h` (for `w` at or above it the count is
`h`; the density chain caps the cut range on the cells where `∞` contributes). -/
lemma infEntryOf_rcnt_below (v : AddValuation K (WithTop ℤ)) (g : InfKind K → Prop) (kind : InfKind K)
    (F : NodeFamily) (n p h : ℕ) (w : ℤ)
    (hw : w < L9.infRung v kind F.J (F.k0 n) (confOf F n) h) :
    rcnt ((infEntryOf v g).rungs kind F n p h) w = 0 := by
  show rcnt (List.replicate h (L9.infRung v kind F.J (F.k0 n) (confOf F n) h)) w = 0
  generalize L9.infRung v kind F.J (F.k0 n) (confOf F n) h = e at hw
  induction h with
  | zero => rfl
  | succ h ih => simp [List.replicate_succ, rcnt, not_le.2 hw, ih]

variable {v : AddValuation K (WithTop ℤ)}

open Classical in
/-- The rungs of `ℒ_∞`: the first applicable entry. -/
noncomputable def readInfRungs :
    List (InfEntry v) → InfKind K → NodeFamily → ℕ → ℕ → ℕ → List ℤ
  | [], _, _, _, _, _ => []
  | e :: T, kind, F, n, p, h =>
    if e.guard kind F n p then e.rungs kind F n p h else readInfRungs T kind F n p h

/-- `ℒ_∞` is covered when some entry's guard holds. -/
def InfCovered (T : List (InfEntry v)) (kind : InfKind K) (F : NodeFamily) (n p : ℕ) : Prop :=
  ∃ e ∈ T, e.guard kind F n p

theorem readInfRungs_sound (T : List (InfEntry v)) (F : NodeFamily) {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hp2 : 2 < p) (hpv : PAdicVal v p) (hr : F.BulkRange n p) (hns : F.CoefInt p)
    (kind : InfKind K) (Ω : ℤ → ℕ → K) (h : ℕ) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hcov : InfCovered T kind F n p) :
    RungRel v (readInfRungs T kind F n p h) (secGram F h (infForm kind F.J (F.k0 n) (confOf F n))) := by
  classical
  induction T with
  | nil =>
    obtain ⟨e, he, -⟩ := hcov
    simp at he
  | cons e T ih =>
    by_cases hg : e.guard kind F n p
    · simp only [readInfRungs, if_pos hg]
      exact e.sound F hn hp hp2 hpv hr hns kind Ω h hΩ hg
    · simp only [readInfRungs, if_neg hg]
      refine ih ?_
      obtain ⟨e', he', hg'⟩ := hcov
      rcases List.mem_cons.1 he' with rfl | hm
      · exact absurd hg' hg
      · exact ⟨e', hm, hg'⟩

end Inf

/-! ### Theorem UR, per prime -/

section Main
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The read-off rung list of the class `r`, from its local datum alone. -/
noncomputable def classRungs (T : List (UREntry v)) (F : NodeFamily) (n p h : ℕ) (r : ℤ) : List ℤ :=
  readRungs T (classKind F r) F n p (F.rdatum n p r) h

/-- The full matrix of the construction: the Gram matrix of the full form `ℒ_𝒫 + ℒ_∞`, with `ℒ_∞` of
the family's own kind (`decaying`, `twisted z`, `moments μ`, `bernoulliTau B`). -/
noncomputable def readMat (kind : InfKind K) (F : NodeFamily) (n : ℕ) (Ω : ℤ → ℕ → K) (h : ℕ) :
    Matrix (Fin h) (Fin h) K :=
  secGram F h (fullForm (confOf F n) F.J Ω (F.coefZ n K) (infForm kind F.J (F.k0 n) (confOf F n)))

/-- `N(w)`: the number of pooled rungs `≤ w` (the classes and `∞`). -/
noncomputable def readN (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) (n p h : ℕ) (w : ℤ) : ℕ :=
  rcnt (readInfRungs TI kind F n p h) w + ∑ r ∈ classLabels F p, rcnt (classRungs T F n p h r) w

/-- `S(w)`: the sum of the pooled rungs `≤ w`. -/
noncomputable def readS (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) (n p h : ℕ) (w : ℤ) : ℤ :=
  rsum (readInfRungs TI kind F n p h) w + ∑ r ∈ classLabels F p, rsum (classRungs T F n p h r) w

/-- The ladder `S(c − 1) + (H − N(c − 1)) c` of the read-off rungs (`R3`). -/
noncomputable def readLadder (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) (n p h : ℕ) (c : ℤ) : ℤ :=
  readS T TI kind F n p h (c - 1) + ((h : ℤ) - (readN T TI kind F n p h (c - 1) : ℤ)) * c

lemma sum_optionU {M : Type*} [AddCommMonoid M] (L : Finset ℤ) (f : Option ℤ → M) :
    ∑ t ∈ insert none (L.image some), f t = f none + ∑ r ∈ L, f (some r) := by
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ hab => Option.some.inj hab)]

/-- **Theorem UR (the read-off), per prime, for the tables `T` (rows) and `TI` (`∞`).** -/
theorem readoff_det_ge (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2 : 2 < p) (hpv : PAdicVal v p)
    (hr : F.BulkRange n p) (hns : F.CoefInt p) (h : ℕ) (Ω : ℤ → ℕ → K)
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hinf : InfCovered TI kind F n p)
    (hcov : ∀ r ∈ classLabels F p, Covered T (classKind F r) F n p (F.rdatum n p r)) (c : ℤ)
    (hc1 : readN T TI kind F n p h (c - 1) < h) (hc2 : h ≤ readN T TI kind F n p h c) :
    ((readLadder T TI kind F n p h c : ℤ) : WithTop ℤ) ≤ v (readMat kind F n Ω h).det := by
  have hc := coefZ_nonneg hp hpv F hn hns
  have hodd : F.reflection = true → p % 2 = 1 := fun _ => by
    rcases hp.eq_two_or_odd with h2 | h2
    · omega
    · exact h2
  set u : Finset (Option ℤ) := insert none ((classLabels F p).image some) with hu
  let l : Option ℤ → List ℤ := fun t => match t with
    | none => readInfRungs TI kind F n p h
    | some r => classRungs T F n p h r
  let H : Option ℤ → Matrix (Fin h) (Fin h) K := fun t => match t with
    | none => secGram F h (infForm kind F.J (F.k0 n) (confOf F n))
    | some r => F.sectorMat n p r Ω h
  have hM : readMat kind F n Ω h = ∑ t ∈ u, H t := by
    rw [hu, sum_optionU]
    unfold readMat
    rw [secGram_full_eq F hn hp.pos hodd Ω h, add_comm]
  have hrel : ∀ t ∈ u, RungRel v (l t) (H t) := by
    intro t ht
    rw [hu, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨r, hrl, rfl⟩
    · exact readInfRungs_sound TI F hn hp hp2 hpv hr hns kind Ω h hΩ hinf
    · exact readRungs_sound T F hn hp hpv r Ω h hΩ hc (classHyp_of_range F hp hp2 hpv hr hrl)
        (hcov r hrl)
  have hN : ∀ w, ∑ t ∈ u, rcnt (l t) w = readN T TI kind F n p h w := by
    intro w; rw [hu, sum_optionU]; rfl
  have hS : ∀ w, ∑ t ∈ u, rsum (l t) w = readS T TI kind F n p h w := by
    intro w; rw [hu, sum_optionU]; rfl
  have key := pooled_ladder_val l H u hrel c (by rw [hN]; exact hc1) (by rw [hN]; exact hc2)
  rw [hS, hN] at key
  rw [hM]
  exact key

/-- **Theorem UR, per prime, with the `ℒ_∞` summand multiplied by a scalar `s` of nonnegative valuation**:
the same ladder bounds the determinant of `M = readMat + (s − 1) • G_∞` (`G_∞` the Gram matrix of `ℒ_∞`).
`s = 1` is `readoff_det_ge`; `s = p^chiShift` is the character case of `universal_readoff`. -/
theorem readoff_det_ge_scaled (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2 : 2 < p) (hpv : PAdicVal v p)
    (hr : F.BulkRange n p) (hns : F.CoefInt p) (h : ℕ) (Ω : ℤ → ℕ → K)
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hinf : InfCovered TI kind F n p)
    (hcov : ∀ r ∈ classLabels F p, Covered T (classKind F r) F n p (F.rdatum n p r)) (s : K) (hs : 0 ≤ v s)
    (M : Matrix (Fin h) (Fin h) K)
    (hMs : M = readMat kind F n Ω h + (s - 1) • secGram F h (infForm kind F.J (F.k0 n) (confOf F n)))
    (c : ℤ)
    (hc1 : readN T TI kind F n p h (c - 1) < h) (hc2 : h ≤ readN T TI kind F n p h c) :
    ((readLadder T TI kind F n p h c : ℤ) : WithTop ℤ) ≤ v M.det := by
  have hc := coefZ_nonneg hp hpv F hn hns
  have hodd : F.reflection = true → p % 2 = 1 := fun _ => by
    rcases hp.eq_two_or_odd with h2 | h2
    · omega
    · exact h2
  set u : Finset (Option ℤ) := insert none ((classLabels F p).image some) with hu
  let l : Option ℤ → List ℤ := fun t => match t with
    | none => readInfRungs TI kind F n p h
    | some r => classRungs T F n p h r
  let H : Option ℤ → Matrix (Fin h) (Fin h) K := fun t => match t with
    | none => s • secGram F h (infForm kind F.J (F.k0 n) (confOf F n))
    | some r => F.sectorMat n p r Ω h
  have hM : M = ∑ t ∈ u, H t := by
    rw [hMs, hu, sum_optionU]
    unfold readMat
    rw [secGram_full_eq F hn hp.pos hodd Ω h]
    show _ = s • _ + _
    rw [sub_smul, one_smul]
    abel
  have hrel : ∀ t ∈ u, RungRel v (l t) (H t) := by
    intro t ht
    rw [hu, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨r, hrl, rfl⟩
    · exact rungRel_smul (readInfRungs_sound TI F hn hp hp2 hpv hr hns kind Ω h hΩ hinf) hs
    · exact readRungs_sound T F hn hp hpv r Ω h hΩ hc (classHyp_of_range F hp hp2 hpv hr hrl)
        (hcov r hrl)
  have hN : ∀ w, ∑ t ∈ u, rcnt (l t) w = readN T TI kind F n p h w := by
    intro w; rw [hu, sum_optionU]; rfl
  have hS : ∀ w, ∑ t ∈ u, rsum (l t) w = readS T TI kind F n p h w := by
    intro w; rw [hu, sum_optionU]; rfl
  have key := pooled_ladder_val l H u hrel c (by rw [hN]; exact hc1) (by rw [hN]; exact hc2)
  rw [hS, hN] at key
  rw [hM]
  exact key

/-- The table of the proved rows, in the order of the reader (`reader.py` `class_type`): L5, L4, L3, L2, L1. -/
def URTable (v : AddValuation K (WithTop ℤ)) : List (UREntry v) :=
  [entryL5 v, entryL4 v, entryL3 v, entryL2 v, entryL1 v]

/-- The table of `ℒ_∞`: `decaying`, and (L9, C37) `twisted`, `moments`, `bernoulliTau`. -/
noncomputable def URInfTable (v : AddValuation K (WithTop ℤ)) : List (InfEntry v) :=
  [infEntryDecaying v, infEntryPolar v, infEntryTwisted v, infEntryMoments v, infEntryBernoulli v]

theorem covered_URTable (k : ClassKind) (F : NodeFamily) (n p : ℕ) (d : NodeDatum) :
    Covered (URTable v) k F n p d :=
  ⟨entryL1 v, by simp [URTable], trivial⟩

theorem infCovered_decaying (F : NodeFamily) (n p : ℕ) :
    InfCovered (URInfTable v) InfKind.decaying F n p :=
  ⟨infEntryDecaying v, by simp [URInfTable], rfl⟩

/-- **Every kind of `ℒ_∞` is covered**, for every family, scale and prime: `universal_readoff`'s `hinf`
holds for all kinds that HOL takes. -/
theorem infCovered_all (kind : InfKind K) (F : NodeFamily) (n p : ℕ) :
    InfCovered (URInfTable v) kind F n p := by
  cases kind with
  | decaying => exact infCovered_decaying F n p
  | twisted z => exact ⟨infEntryTwisted v, by simp [URInfTable], z, rfl⟩
  | moments μ => exact ⟨infEntryMoments v, by simp [URInfTable], μ, rfl⟩
  | bernoulliTau B => exact ⟨infEntryBernoulli v, by simp [URInfTable], B, rfl⟩

/-- **`universal_readoff`** (C01, Theorem UR, per prime).  For every design the tables cover (the classes
of every family; `ℒ_∞` of kind `decaying`), at every prime `p` that is in the bulk range of the family
and not special: the valuation of the determinant of the full form is at least the ladder
`S(c − 1) + (H − N(c − 1)) c` of the read-off rungs of the classes and of `∞`, where `c` is the cut
(`N(c − 1) < H ≤ N(c)`).  Hypotheses: `p` prime in the bulk range (`F.BulkRange n p`, `p² >` positions and
windows; `2 < p`), `p ∉ Special` (coefficients `p`-integral), `hΩ` (pole constants integral). -/
theorem universal_readoff_integral (kind : InfKind K) (F : NodeFamily) {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hp2 : 2 < p) (hpv : PAdicVal v p) (hr : F.BulkRange n p) (hns : F.CoefInt p) (h : ℕ)
    (Ω : ℤ → ℕ → K) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hinf : InfCovered (URInfTable v) kind F n p) (c : ℤ)
    (hc1 : readN (URTable v) (URInfTable v) kind F n p h (c - 1) < h)
    (hc2 : h ≤ readN (URTable v) (URInfTable v) kind F n p h c) :
    ((readLadder (URTable v) (URInfTable v) kind F n p h c : ℤ) : WithTop ℤ) ≤
      v (readMat kind F n Ω h).det :=
  readoff_det_ge (URTable v) (URInfTable v) kind F hn hp hp2 hpv hr hns h Ω hΩ hinf
    (fun r _ => covered_URTable _ _ _ _ _) c hc1 hc2

end Main


/-! ### The character shift: scaling the coefficients scales the determinant -/

section Shift
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma readRungs_chiScale (T : List (UREntry v)) (k : ClassKind) (F : NodeFamily) (a : ℚ) (n p : ℕ)
    (d d' : NodeDatum) (hd : d'.shape = d.shape) (h : ℕ) :
    readRungs T k (F.chiScale a) n p d' h = readRungs T k F n p d h := by
  classical
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨hg, hr⟩ := e.inv k F a n p d d' hd
    by_cases hge : e.guard k F n p d
    · simp only [readRungs, if_pos (hg.2 hge), if_pos hge]
      exact hr h
    · simp only [readRungs, if_neg (fun x => hge (hg.1 x)), if_neg hge]
      exact ih

lemma classRungs_chiScale (T : List (UREntry v)) (F : NodeFamily) (a : ℚ) (n p h : ℕ) (r : ℤ) :
    classRungs T (F.chiScale a) n p h r = classRungs T F n p h r := by
  unfold classRungs
  exact readRungs_chiScale T _ F a n p _ _ (rdatum_chiScale_shape F a n p r) h

lemma readInfRungs_chiScale (T : List (InfEntry v)) (kind : InfKind K) (F : NodeFamily) (a : ℚ)
    (n p h : ℕ) : readInfRungs T kind (F.chiScale a) n p h = readInfRungs T kind F n p h := by
  classical
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨hg, hr⟩ := e.inv kind F a n p
    by_cases hge : e.guard kind F n p
    · simp only [readInfRungs, if_pos (hg.2 hge), if_pos hge]
      exact hr h
    · simp only [readInfRungs, if_neg (fun x => hge (hg.1 x)), if_neg hge]
      exact ih

lemma readN_chiScale (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) (a : ℚ) (n p h : ℕ) (w : ℤ) :
    readN T TI kind (F.chiScale a) n p h w = readN T TI kind F n p h w := by
  unfold readN
  rw [readInfRungs_chiScale]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [classRungs_chiScale]

lemma readS_chiScale (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) (a : ℚ) (n p h : ℕ) (w : ℤ) :
    readS T TI kind (F.chiScale a) n p h w = readS T TI kind F n p h w := by
  unfold readS
  rw [readInfRungs_chiScale]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [classRungs_chiScale]

lemma readLadder_chiScale (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K)
    (F : NodeFamily) (a : ℚ) (n p h : ℕ) (c : ℤ) :
    readLadder T TI kind (F.chiScale a) n p h c = readLadder T TI kind F n p h c := by
  unfold readLadder
  rw [readS_chiScale, readN_chiScale]

lemma charZero_of_padicVal {p : ℕ} (hpv : PAdicVal v p) : CharZero K := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hn0
  have := hpv.nat n (Nat.pos_of_ne_zero hn0)
  rw [hn, AddValuation.map_zero] at this
  exact absurd this (by simp)

lemma coefZ_chiScale [CharZero K] {F : NodeFamily} (hc : ∃ c0, F.character = some c0) (a : ℚ) (n : ℕ) (k : ℤ) :
    (F.chiScale a).coefZ n K k = (a : K) * F.coefZ n K k := by
  obtain ⟨c0, hc0⟩ := hc
  unfold NodeFamily.coefZ NodeFamily.coeffAt
  simp only [NodeFamily.chiScale, hc0, Option.map_some]
  push_cast
  ring

lemma secGram_smul (F : NodeFamily) (h : ℕ) (a : K) (L : PolyForm K) :
    secGram F h (a • L) = a • secGram F h L := by
  unfold secGram
  split_ifs <;> (ext r s; simp [gramPAdd, gram])

lemma readMat_chiScale [CharZero K] {F : NodeFamily} (hc : ∃ c0, F.character = some c0) (a : ℚ)
    (n : ℕ) (kind : InfKind K) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hinf : secGram (F.chiScale a) h (infForm kind (F.chiScale a).J ((F.chiScale a).k0 n)
      (confOf (F.chiScale a) n)) = (a : K) • secGram F h (infForm kind F.J (F.k0 n) (confOf F n))) :
    readMat kind (F.chiScale a) n (fun x s => (a : K) * Ω x s) h =
      (a : K) • readMat kind F n Ω h := by
  unfold readMat
  have e1 : confOf (F.chiScale a) n = confOf F n := rfl
  have e2 : (F.chiScale a).coefZ n K = fun k => (a : K) * F.coefZ n K k :=
    funext fun k => coefZ_chiScale hc a n k
  have e3 : fullForm (confOf (F.chiScale a) n) (F.chiScale a).J (fun x s => (a : K) * Ω x s)
      ((F.chiScale a).coefZ n K) (infForm kind (F.chiScale a).J ((F.chiScale a).k0 n)
        (confOf (F.chiScale a) n)) =
      PolyForm.ofGerms (pointFormG (confOf F n) F.J (fun x s => (a : K) * Ω x s)
        (fun k => (a : K) * F.coefZ n K k)) +
      infForm kind (F.chiScale a).J ((F.chiScale a).k0 n) (confOf (F.chiScale a) n) := by
    unfold fullForm; rw [e1, e2]; rfl
  rw [e3, map_add, hinf]
  have e4 : PolyForm.ofGerms (pointFormG (confOf F n) F.J (fun x s => (a : K) * Ω x s)
      (fun k => (a : K) * F.coefZ n K k)) =
      (a : K) • PolyForm.ofGerms (pointFormG (confOf F n) F.J Ω (F.coefZ n K)) := by
    ext g
    simp [PolyForm.ofGerms, pointFormG_smul]
  rw [e4, secGram_smul, ← smul_add]
  congr 1
  unfold fullForm
  rw [map_add]
  rfl

/-- Scaling the character by `a` and the pole constants by `a`: `readMat` of the scaled family plus
`(a − 1) • G_∞` is `a • readMat` (the `ℒ_∞` part is not scaled by `chiScale`). -/
lemma readMat_chiScale_shift [CharZero K] {F : NodeFamily} (hc : ∃ c0, F.character = some c0) (a : ℚ)
    (n : ℕ) (kind : InfKind K) (Ω : ℤ → ℕ → K) (h : ℕ) :
    (a : K) • readMat kind F n Ω h =
      readMat kind (F.chiScale a) n (fun x s => (a : K) * Ω x s) h +
        ((a : K) - 1) • secGram F h (infForm kind F.J (F.k0 n) (confOf F n)) := by
  unfold readMat
  have e1 : confOf (F.chiScale a) n = confOf F n := rfl
  have e2 : (F.chiScale a).coefZ n K = fun k => (a : K) * F.coefZ n K k :=
    funext fun k => coefZ_chiScale hc a n k
  have e3 : fullForm (confOf (F.chiScale a) n) (F.chiScale a).J (fun x s => (a : K) * Ω x s)
      ((F.chiScale a).coefZ n K) (infForm kind (F.chiScale a).J ((F.chiScale a).k0 n)
        (confOf (F.chiScale a) n)) =
      PolyForm.ofGerms (pointFormG (confOf F n) F.J (fun x s => (a : K) * Ω x s)
        (fun k => (a : K) * F.coefZ n K k)) +
      infForm kind F.J (F.k0 n) (confOf F n) := by
    unfold fullForm; rw [e1, e2]; rfl
  have e4 : PolyForm.ofGerms (pointFormG (confOf F n) F.J (fun x s => (a : K) * Ω x s)
      (fun k => (a : K) * F.coefZ n K k)) =
      (a : K) • PolyForm.ofGerms (pointFormG (confOf F n) F.J Ω (F.coefZ n K)) := by
    ext g
    simp [PolyForm.ofGerms, pointFormG_smul]
  rw [e3, map_add, e4, secGram_smul]
  have e5 : fullForm (confOf F n) F.J Ω (F.coefZ n K) (infForm kind F.J (F.k0 n) (confOf F n)) =
      PolyForm.ofGerms (pointFormG (confOf F n) F.J Ω (F.coefZ n K)) +
        infForm kind F.J (F.k0 n) (confOf F n) := rfl
  have e6 : ∀ L : PolyForm K, secGram (F.chiScale a) h L = secGram F h L := fun L => rfl
  simp only [e6]
  rw [e5, map_add, smul_add, sub_smul, one_smul]
  abel

lemma pvr_chiShift {p : ℕ} (hp : p.Prime) (m : ℕ) : padicValRat p ((p : ℚ) ^ m) = m := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.pow, padicValRat.self hp.one_lt]
  simp

end Shift

/-! ### Theorem UR with the character shift -/

section Final
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma special_chiScale (F : NodeFamily) (a : ℚ) (p : ℕ) : (F.chiScale a).Special p ↔ F.Special p := by
  unfold NodeFamily.Special NodeFamily.chiScale NodeFamily.zval
  cases hc : F.character <;> simp

/-- The shifted character values are `p`-integral. -/
lemma chiInt_chiScale (F : NodeFamily) {p : ℕ} (hp : p.Prime) :
    (F.chiScale ((p : ℚ) ^ F.chiShift p)).ChiInt p := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro c' hc' i hi
  unfold NodeFamily.chiScale at hc'
  rcases hF : F.character with _ | c0
  · simp [hF] at hc'
  · simp only [hF, Option.map_some, Option.some.injEq] at hc'
    subst hc'
    simp only at hi ⊢
    by_cases hx : c0.value i = 0
    · left; simp [hx]
    · right
      have hxa : ((p : ℚ) ^ F.chiShift p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      rw [padicValRat.mul hxa hx, pvr_chiShift hp]
      have hle : (-(padicValRat p (c0.value i))).toNat ≤ F.chiShift p := by
        unfold NodeFamily.chiShift
        rw [hF]
        exact Finset.le_sup (f := fun i => (-(padicValRat p (c0.value i))).toNat) (Finset.mem_range.2 hi)
      omega

/-- **`universal_readoff`** (C01, Theorem UR, per prime), with the character shift.  For every design the
tables cover (the classes of every family; `ℒ_∞` of kind `decaying`, or a family without character), at every
prime `p` in the bulk range of the family that is not a twist place (`¬ F.Special p`): the valuation of the
determinant of the full form is at least the ladder `S(c − 1) + (H − N(c − 1)) c` of the read-off rungs of
the classes and of `∞` (`c` the cut), minus the shift `h · chiShift F p`, `chiShift = max_i (−v_p(χ i))₊`
(`0` when the character values are `p`-integral).  Hypotheses: `p` prime in the bulk range
(`F.BulkRange n p`; `2 < p`), `¬ F.Special p`, `hΩ` (pole constants integral), the cut. -/
theorem universal_readoff (kind : InfKind K) (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hp2 : 2 < p) (hpv : PAdicVal v p) (hr : F.BulkRange n p) (hns : ¬ F.Special p)
    (h : ℕ) (Ω : ℤ → ℕ → K)
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hinf : InfCovered (URInfTable v) kind F n p) (c : ℤ)
    (hc1 : readN (URTable v) (URInfTable v) kind F n p h (c - 1) < h)
    (hc2 : h ≤ readN (URTable v) (URInfTable v) kind F n p h c) :
    ((readLadder (URTable v) (URInfTable v) kind F n p h c - (h : ℤ) * (F.chiShift p : ℤ) : ℤ) :
      WithTop ℤ) ≤ v (readMat kind F n Ω h).det := by
  by_cases hch : F.character = none
  · have hsh : F.chiShift p = 0 := by simp [NodeFamily.chiShift, hch]
    have hci : F.CoefInt p := ⟨hns, fun c hc => by simp [hch] at hc⟩
    have := universal_readoff_integral kind F hn hp hp2 hpv hr hci h Ω hΩ hinf c hc1 hc2
    simpa [hsh] using this
  · obtain ⟨c0, hc0⟩ : ∃ c0, F.character = some c0 := Option.ne_none_iff_exists'.mp hch
    haveI : CharZero K := charZero_of_padicVal hpv
    set m := F.chiShift p with hm
    set a : ℚ := (p : ℚ) ^ m with ha
    have ha0 : a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hci : (F.chiScale a).CoefInt p :=
      ⟨fun hs => hns ((special_chiScale F a p).1 hs), chiInt_chiScale F hp⟩
    have hr' : (F.chiScale a).BulkRange n p := hr
    have hΩ' : ∀ x s, 0 ≤ v ((a : K) * Ω x s) := by
      intro x s
      rw [AddValuation.map_mul]
      have : 0 ≤ v (a : K) := by
        rw [v_ratCast hpv a ha0, ha, pvr_chiShift hp]
        exact_mod_cast Nat.zero_le m
      exact add_nonneg this (hΩ x s)
    have hva0 : 0 ≤ v (a : K) := by
      rw [v_ratCast hpv a ha0, ha, pvr_chiShift hp]
      exact_mod_cast Nat.zero_le m
    obtain ⟨e, he, hge⟩ := hinf
    have hinfF : InfCovered (URInfTable v) kind (F.chiScale a) n p :=
      ⟨e, he, ((e.inv kind F a n p).1).2 hge⟩
    have hint := readoff_det_ge_scaled (URTable v) (URInfTable v) kind (F.chiScale a) hn hp hp2 hpv hr' hci h
      (fun x s => (a : K) * Ω x s) hΩ' hinfF (fun r _ => covered_URTable _ _ _ _ _) (a : K) hva0
      ((a : K) • readMat kind F n Ω h)
      (readMat_chiScale_shift ⟨c0, hc0⟩ a n kind Ω h) c
      (by rw [readN_chiScale]; exact hc1) (by rw [readN_chiScale]; exact hc2)
    rw [readLadder_chiScale, Matrix.det_smul, Fintype.card_fin,
      AddValuation.map_mul, AddValuation.map_pow] at hint
    have hva : v (a : K) = ((m : ℤ) : WithTop ℤ) := by
      rw [v_ratCast hpv a ha0, ha, pvr_chiShift hp]
    rw [hva] at hint
    generalize v (readMat kind F n Ω h).det = x at hint ⊢
    induction x using WithTop.recTopCoe with
    | top => exact le_top
    | coe y =>
      have : h • ((m : ℤ) : WithTop ℤ) = (((h : ℤ) * m : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      rw [this, ← WithTop.coe_add, WithTop.coe_le_coe] at hint
      rw [WithTop.coe_le_coe]
      omega

end Final

/-! ### The normaliser -/

section Content
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **`universal_readoff` with the normaliser** (UR steps 2–7, `c_p = v_p(N(n) det)`): the valuation of the
normalised determinant is at least the ladder plus `normVal`. -/
theorem universal_readoff_content (P : PointForm) (kind : InfKind K) (F : NodeFamily) {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hp2 : 2 < p) (hpv : PAdicVal v p) (hr : F.BulkRange n p)
    (hns : ¬ F.Special p) (h : ℕ)
    (Ω : ℤ → ℕ → K) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hinf : InfCovered (URInfTable v) kind F n p) (hint : ∀ np ∈ P.norm, (np.expo n).den = 1) (c : ℤ)
    (hc1 : readN (URTable v) (URInfTable v) kind F n p h (c - 1) < h)
    (hc2 : h ≤ readN (URTable v) (URInfTable v) kind F n p h c) :
    ∃ m : ℤ, (m : ℚ) = P.normVal n p ∧
      ((readLadder (URTable v) (URInfTable v) kind F n p h c - (h : ℤ) * (F.chiShift p : ℤ) + m : ℤ) :
        WithTop ℤ) ≤ v ((P.normNum n : K) * (readMat kind F n Ω h).det) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hN : P.normNum n ≠ 0 := by
    unfold PointForm.normNum
    refine List.prod_ne_zero (fun h0 => ?_)
    obtain ⟨np, _, he⟩ := List.mem_map.mp h0
    exact factor_zpow_ne_zero P.H n np _ he
  refine ⟨padicValRat p (P.normNum n), padicValRat_normNum P n hint, ?_⟩
  have hU := universal_readoff kind F hn hp hp2 hpv hr hns h Ω hΩ hinf c hc1 hc2
  rw [AddValuation.map_mul, v_ratCast hpv _ hN]
  have e : ((readLadder (URTable v) (URInfTable v) kind F n p h c - (h : ℤ) * (F.chiShift p : ℤ) +
      padicValRat p (P.normNum n) : ℤ) : WithTop ℤ) = ((padicValRat p (P.normNum n) : ℤ) : WithTop ℤ) +
        ((readLadder (URTable v) (URInfTable v) kind F n p h c - (h : ℤ) * (F.chiShift p : ℤ) : ℤ) :
          WithTop ℤ) := by
    rw [add_comm]; rfl
  rw [e]
  exact add_le_add (le_refl _) hU

end Content

/-! ### The representation maximum -/

section Max
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma readMat_eq_hankel (kind : InfKind K) {F : NodeFamily} (hF : F.reflection = false) (n : ℕ)
    (Ω : ℤ → ℕ → K) (h : ℕ) :
    readMat kind F n Ω h = hankelMat (fullForm (confOf F n) F.J Ω (F.coefZ n K)
      (infForm kind F.J (F.k0 n) (confOf F n))) h := by
  ext r s
  simp [readMat, secGram, hF, gramPAdd, gram, hankelMat, pow_add]

/-- **Theorem UR (2), the maximum over representations, one-sided designs.**  If the construction form
`L` equals `r g • L_g` for each `g` of a finite family (Lemmas G-a, G-b, G-c: `UR/Representations`), and each
`L_g` is the full form of a one-sided family `F g` with the ladder bound `lad g` (`universal_readoff`), then
`v det H_h(L) ≥ max_g (h · v(r g) + lad g)`.  The identity representation is the family `{id}`. -/
theorem universal_readoff_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (n : ℕ) (h : ℕ)
    (kind : ι → InfKind K) (F : ι → NodeFamily) (hF : ∀ g ∈ s, (F g).reflection = false)
    (Ω : ι → ℤ → ℕ → K) (L : PolyForm K) (r : ι → K)
    (hrep : ∀ g ∈ s, L = r g • fullForm (confOf (F g) n) (F g).J (Ω g) ((F g).coefZ n K)
      (infForm (kind g) (F g).J ((F g).k0 n) (confOf (F g) n)))
    (lad : ι → ℤ)
    (hlad : ∀ g ∈ s, ((lad g : ℤ) : WithTop ℤ) ≤ v (readMat (kind g) (F g) n (Ω g) h).det) :
    s.sup' hs (fun g => h • v (r g) + ((lad g : ℤ) : WithTop ℤ)) ≤ v (hankelMat L h).det :=
  det_val_ge_sup v s hs L r _ h lad hrep (fun g hg => by
    rw [← readMat_eq_hankel (kind g) (hF g hg)]; exact hlad g hg)

/-- The test basis of the sector: `X^i`, or `(X²)^i` for a reflected family. -/
noncomputable def secBasis (b : Bool) (h : ℕ) : Fin h → Polynomial K :=
  fun r => if b = true then ((Polynomial.X : Polynomial K) ^ 2) ^ (r : ℕ)
    else (Polynomial.X : Polynomial K) ^ (r : ℕ)

lemma readMat_eq_gram (kind : InfKind K) (F : NodeFamily) (n : ℕ) (Ω : ℤ → ℕ → K) (h : ℕ) :
    readMat kind F n Ω h = gram (fullForm (confOf F n) F.J Ω (F.coefZ n K)
      (infForm kind F.J (F.k0 n) (confOf F n))) (secBasis F.reflection h) (secBasis F.reflection h) := by
  unfold readMat secGram
  by_cases hF : F.reflection = true
  · simp [hF, secBasis, gramPAdd] <;> rfl
  · simp [hF, secBasis, gramPAdd] <;> rfl

/-- **Theorem UR (2), the maximum over representations, every family** (one-sided or reflected, all members
of the same sector `refl`): if `L = r g • L_g` for each `g` (Lemmas G-a, G-b, G-c of `UR/Representations`)
and `L_g` is the full form of `F g` with the ladder bound `lad g` (`universal_readoff`), then
`v det gram(L) ≥ max_g (h · v(r g) + lad g)` on the basis `secBasis refl` (`X^i`, or `(X²)^i`). -/
theorem universal_readoff_max_gram {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (n : ℕ) (h : ℕ)
    (refl : Bool) (kind : ι → InfKind K) (F : ι → NodeFamily) (hF : ∀ g ∈ s, (F g).reflection = refl)
    (Ω : ι → ℤ → ℕ → K) (L : PolyForm K) (r : ι → K)
    (hrep : ∀ g ∈ s, L = r g • fullForm (confOf (F g) n) (F g).J (Ω g) ((F g).coefZ n K)
      (infForm (kind g) (F g).J ((F g).k0 n) (confOf (F g) n)))
    (lad : ι → ℤ)
    (hlad : ∀ g ∈ s, ((lad g : ℤ) : WithTop ℤ) ≤ v (readMat (kind g) (F g) n (Ω g) h).det) :
    s.sup' hs (fun g => h • v (r g) + ((lad g : ℤ) : WithTop ℤ)) ≤
      v (gram L (secBasis refl h) (secBasis refl h)).det :=
  det_val_ge_sup_gram v s hs L r _ (secBasis refl h) (secBasis refl h) lad hrep (fun g hg => by
    have := hlad g hg
    rw [readMat_eq_gram, hF g hg] at this
    exact this)

end Max

end CatalanCore.Uniform.Content.Generic.UR
