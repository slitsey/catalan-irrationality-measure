module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR.Copied

open Filter Finset CatalanCore.Uniform.Content.Generic.HOL
open scoped Topology

/-- Copied from `UR/RowLownerLambdaMaster.lean:81`. -/
structure CauchyRankGeometry where
  commonRank : ℕ
  suffix : ℕ
  deleted : List ℕ
  mode : ℕ := 0

/-- Copied from `UR/RowLownerLambdaMaster.lean:87`. -/
def CauchyRankGeometry.dimension (g : CauchyRankGeometry) : ℕ :=
  (rowSet g.commonRank g.suffix g.deleted).card

/-- Rational geometry and one displacement slope per arm of the source list.
Copied from `UR/RowLownerLambdaMaster.lean:91`. -/
structure CauchyRankMode where
  suffixRatio : ℚ
  extraSuffix : ℕ := 0
  armMoves : List ℚ := []
  deriving Inhabited

/-- A fixed legal rank calendar, a paired-deletion depth, and finitely many suffix modes.
Copied from `UR/RowLownerLambdaMaster.lean:98`. -/
structure CauchyRankParams where
  stride : ℕ
  depth : ℕ
  modes : List CauchyRankMode

/-- The source scheme supplies the point-form header. The finite frame reads the terms and
    offset at the original common rank and mode, and reads the geometry at the member key.
Copied from `UR/RowLownerLambdaMaster.lean:105`. -/
structure RankCauchyScheme where
  source : CauchyScheme
  geometryAt : ℕ → CauchyRankGeometry
  termsAt : ℕ → ℕ → List (ℚ × ℕ × ℚ)
  e0At : ℕ → ℕ → ℚ
  scaleAt : ℕ → ℕ
  primeBound : ℕ → ℕ
  parameters : Option CauchyRankParams := none

/-- Copied from `UR/RowLownerLambdaMaster.lean:124`. -/
def CauchyRankParams.Covers (P : CauchyRankParams) (S : CauchyScheme) : Prop :=
  0 < P.stride ∧ P.modes ≠ [] ∧
    (∀ mode ∈ P.modes, 0 ≤ mode.suffixRatio ∧
      mode.armMoves.length = S.terms.length ∧ ∀ g ∈ mode.armMoves, 0 ≤ g) ∧
    ∀ t ∈ S.terms, 0 < t.1 ∧ t.1 ≤ 1 ∧ 0 < t.2.1

/-- Copied from `UR/RowLownerLambdaMaster.lean:130`. -/
def CauchyRankParams.mode (P : CauchyRankParams) (i : ℕ) : CauchyRankMode :=
  P.modes[i]?.getD default

/-- Copied from `UR/RowLownerLambdaMaster.lean:133`. -/
def CauchyRankParams.move (P : CauchyRankParams) (r mode arm : ℕ) : ℕ :=
  ⌊((P.mode mode).armMoves[arm]?.getD 0) * (r : ℚ)⌋₊

/-- A key encodes the stride index, then a mode and a mask of deleted labels.
    Invalid masks use a later full frame. This keeps bounded-rank sets of keys finite.
Copied from `UR/RowLownerLambdaMaster.lean:138`. -/
def CauchyRankParams.geometryAt (P : CauchyRankParams) (i : ℕ) : CauchyRankGeometry :=
  let (j, code) := Nat.unpair i
  let mode := code % max 1 P.modes.length
  let mask := code / max 1 P.modes.length
  let r := P.stride * (j + 1)
  let deleted := (List.range r).filter fun t => mask.testBit t
  let legal := mask < 2 ^ r ∧ deleted.length ≤ P.depth
  let rank := if legal then r else P.stride * (j + code + 1)
  let suffix := ⌊(P.mode mode).suffixRatio * (rank : ℚ)⌋₊ + (P.mode mode).extraSuffix
  ⟨rank, suffix, if legal then deleted else [], mode⟩

/-- Copied from `UR/RowLownerLambdaMaster.lean:149`. -/
def CauchyRankParams.termsAt (P : CauchyRankParams) (S : CauchyScheme)
    (r mode : ℕ) : List (ℚ × ℕ × ℚ) :=
  S.terms.zipIdx.map fun (t, i) => (t.1 + (P.move r mode i : ℚ), t.2)

/-- Copied from `UR/RowLownerLambdaMaster.lean:153`. -/
def CauchyRankParams.e0At (P : CauchyRankParams) (S : CauchyScheme)
    (r mode : ℕ) : ℚ :=
  (S.terms.zipIdx.map fun (t, i) =>
    (t.2.1 : ℚ) * t.2.2 *
      (∑ v ∈ range (P.move r mode i), ((t.1 + (v : ℚ)) ^ (t.2.1 + 1))⁻¹)).sum

/-- Copied from `UR/RowLownerLambdaMaster.lean:159`. -/
def CauchyRankParams.suffixFactor (P : CauchyRankParams) : ℕ :=
  (P.modes.map fun m => m.suffixRatio.num.natAbs + m.extraSuffix).foldr max 0

/-- Copied from `UR/RowLownerLambdaMaster.lean:162`. -/
def CauchyRankParams.moveFactor (P : CauchyRankParams) : ℕ :=
  ((P.modes.flatMap CauchyRankMode.armMoves).map fun q => q.num.natAbs).foldr max 0

/-- Copied from `UR/RowLownerLambdaMaster.lean:165`. -/
def CauchyRankParams.spanFactor (P : CauchyRankParams) : ℕ := 1 + 2 * P.suffixFactor

/-- Coefficient and cleared pole heights, with room for both alternating grids.
Copied from `UR/RowLownerLambdaMaster.lean:168`. -/
def CauchyRankParams.heightFactor (P : CauchyRankParams) (S : CauchyScheme) : ℕ :=
  max P.spanFactor ((S.terms.map fun t =>
    max t.2.2.den
      (t.1.num.natAbs + t.1.den * (P.moveFactor + P.spanFactor))).foldr max 0)

/-- An exclusive entry-denominator window obtained directly from the design parameters.
Copied from `UR/RowLownerLambdaMaster.lean:174`. -/
def CauchyRankParams.primeBound (P : CauchyRankParams) (S : CauchyScheme) (i : ℕ) : ℕ :=
  P.heightFactor S * (P.geometryAt i).commonRank + 1

/-- Copied from `UR/RowLownerLambdaMaster.lean:177`. -/
private theorem rank_floor_mul_le (q : ℚ) (r : ℕ) :
    ⌊q * (r : ℚ)⌋₊ ≤ q.num.natAbs * r := by
  have hq : q ≤ (q.num.natAbs : ℚ) := by
    have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
      have hi : q.num ≤ (q.num.natAbs : ℤ) := Int.le_natAbs
      simpa only [Int.cast_natCast] using (Int.cast_mono (R := ℚ) hi)
    have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ ≤ (q.num.natAbs : ℚ) := (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr
        (hnum.trans (le_mul_of_one_le_right (by positivity : (0 : ℚ) ≤ q.num.natAbs) hd))
  have hh := Nat.floor_mono (mul_le_mul_of_nonneg_right hq (show (0 : ℚ) ≤ r by positivity))
  simpa only [← Nat.cast_mul, Nat.floor_natCast] using hh

/-- Copied from `UR/RowLownerLambdaMaster.lean:191`. -/
private theorem rank_mode_mem (P : CauchyRankParams) {mode : ℕ}
    (hm : mode < P.modes.length) : P.mode mode ∈ P.modes := by
  unfold CauchyRankParams.mode
  rw [List.getElem?_eq_getElem hm, Option.getD_some]
  exact List.getElem_mem hm

/-- Copied from `UR/RowLownerLambdaMaster.lean:197`. -/
private theorem rank_move_le (P : CauchyRankParams) (r mode j : ℕ)
    (hm : mode < P.modes.length) : P.move r mode j ≤ P.moveFactor * r := by
  apply (rank_floor_mul_le _ _).trans
  apply Nat.mul_le_mul_right
  unfold CauchyRankParams.moveFactor
  cases h : (P.mode mode).armMoves[j]? with
  | none => simp
  | some g =>
    rw [Option.getD_some]
    apply HOL.le_foldr_max
    apply List.mem_map.mpr
    refine ⟨g, List.mem_flatMap.mpr ⟨P.mode mode, rank_mode_mem P hm, ?_⟩, rfl⟩
    exact List.mem_of_getElem? h

/-- Copied from `UR/RowLownerLambdaMaster.lean:211`. -/
private theorem rank_geometry_bounds (P : CauchyRankParams) (S : CauchyScheme)
    (hP : P.Covers S) (i : ℕ) :
    let g := P.geometryAt i
    0 < g.commonRank ∧ g.mode < P.modes.length ∧
      g.suffix ≤ P.suffixFactor * g.commonRank := by
  dsimp only [CauchyRankParams.geometryAt]
  rcases Nat.unpair i with ⟨j, code⟩
  let r := P.stride * (j + 1)
  let mode := code % max 1 P.modes.length
  have hm0 : 0 < P.modes.length := by
    simpa only [List.length_pos_iff] using hP.2.1
  have hm : mode < P.modes.length := by
    change code % max 1 P.modes.length < P.modes.length
    rw [max_eq_right hm0]
    exact Nat.mod_lt _ hm0
  have hmode := rank_mode_mem P hm
  have hr : ∀ k, 0 < P.stride * (k + 1) := fun k => Nat.mul_pos hP.1 (by omega)
  have hSuffix : ∀ r : ℕ, 0 < r →
      ⌊(P.mode mode).suffixRatio * (r : ℚ)⌋₊ + (P.mode mode).extraSuffix ≤
        P.suffixFactor * r := by
    intro r hr
    have hB : (P.mode mode).suffixRatio.num.natAbs + (P.mode mode).extraSuffix ≤
        P.suffixFactor := HOL.le_foldr_max (List.mem_map.mpr ⟨_, hmode, rfl⟩)
    have hE : (P.mode mode).extraSuffix ≤ (P.mode mode).extraSuffix * r :=
      Nat.le_mul_of_pos_right _ hr
    calc
      _ ≤ (P.mode mode).suffixRatio.num.natAbs * r + (P.mode mode).extraSuffix * r :=
        Nat.add_le_add (rank_floor_mul_le _ _) hE
      _ = ((P.mode mode).suffixRatio.num.natAbs + (P.mode mode).extraSuffix) * r := by
        rw [add_mul]
      _ ≤ _ := Nat.mul_le_mul_right r hB
  split <;> exact ⟨hr _, hm, hSuffix _ (hr _)⟩

/-- Copied from `UR/RowLownerLambdaMaster.lean:244`. -/
theorem rank_height_bounds (P : CauchyRankParams) (S : CauchyScheme)
    (hP : P.Covers S) (i : ℕ) :
    let g := P.geometryAt i
    let last := g.commonRank + 2 * g.suffix
    let B := P.heightFactor S * g.commonRank
    last ≤ B ∧ ∀ (t : ℚ × ℕ × ℚ) (j : ℕ), t ∈ S.terms →
      t.2.2.den ≤ B ∧ t.1.num.natAbs + t.1.den * (P.move g.commonRank g.mode j + last) ≤ B := by
  dsimp only
  let g := P.geometryAt i
  obtain ⟨hr, hm, hS⟩ := rank_geometry_bounds P S hP i
  let last := g.commonRank + 2 * g.suffix
  have hlast : last ≤ P.spanFactor * g.commonRank := by
    dsimp [last, CauchyRankParams.spanFactor]
    rw [add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hS) _
  refine ⟨hlast.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), fun t j ht => ?_⟩
  have hC : max t.2.2.den
        (t.1.num.natAbs + t.1.den * (P.moveFactor + P.spanFactor)) ≤ P.heightFactor S := by
    unfold CauchyRankParams.heightFactor
    apply le_trans _ (le_max_right _ _)
    exact HOL.le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine ⟨(le_max_left _ _).trans (hC.trans (Nat.le_mul_of_pos_right _ hr)), ?_⟩
  have hmv := rank_move_le P g.commonRank g.mode j hm
  calc
    _ ≤ t.1.num.natAbs * g.commonRank +
        t.1.den * ((P.moveFactor + P.spanFactor) * g.commonRank) := by
      apply Nat.add_le_add (Nat.le_mul_of_pos_right _ hr)
      apply Nat.mul_le_mul_left
      rw [add_mul]
      exact Nat.add_le_add hmv hlast
    _ = (t.1.num.natAbs + t.1.den * (P.moveFactor + P.spanFactor)) * g.commonRank := by
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hC)


/-- Copied from `UR/RowLownerLambdaMaster.lean:279`. -/
def RankCauchyScheme.ofTranslated (S : CauchyScheme) (P : CauchyRankParams) :
    RankCauchyScheme where
  source := S
  geometryAt := P.geometryAt
  termsAt := P.termsAt S
  e0At := P.e0At S
  scaleAt i := (P.geometryAt i).commonRank
  primeBound := P.primeBound S
  parameters := some P

/-- Copied from `UR/RowLownerLambdaMaster.lean:289`. -/
def RankCauchyScheme.memberScheme (D : RankCauchyScheme) (i : ℕ) : CauchyScheme :=
  let g := D.geometryAt i
  ⟨D.termsAt g.commonRank g.mode,
    (⟨(g.suffix : ℚ) / (g.dimension : ℚ), g.deleted⟩ : FrameGeometry).toParams⟩

/-- Copied from `UR/RowLownerLambdaMaster.lean:294`. -/
noncomputable def RankCauchyScheme.frame (D : RankCauchyScheme)
    {K : Type*} [Field K] (i : ℕ) (x : K) : CauchyFrame K :=
  let g := D.geometryAt i
  frameOfCell (RatData.ofTerms (D.termsAt g.commonRank g.mode))
    (x - (D.e0At g.commonRank g.mode : K)) g.commonRank g.suffix g.deleted

/-- Copied from `UR/RowLownerLambdaMaster.lean:396`. -/
theorem rank_zip_mem {α : Type*} {L : List α} {x : α} {j : ℕ}
    (hx : (x, j) ∈ L.zipIdx) : x ∈ L := by
  have hh : x ∈ L.zipIdx.map Prod.fst := List.mem_map.mpr ⟨(x, j), hx, rfl⟩
  simpa only [List.zipIdx_map_fst] using hh

/-- Copied from `UR/RowLownerLambdaMaster.lean:1347`. -/
theorem rankCauchy_scale_cofinal_of_translated (S : CauchyScheme) (P : CauchyRankParams)
    (hP : P.Covers S) :
    Tendsto (RankCauchyScheme.ofTranslated S P).scaleAt atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  let k := max 1 P.modes.length
  let T := max R (k * 2 ^ R)
  filter_upwards [eventually_gt_atTop (T * T + T + T)] with i hi
  change R ≤ (P.geometryAt i).commonRank
  by_contra! hs
  rcases he : Nat.unpair i with ⟨j, code⟩
  have hpair : Nat.pair j code = i := Nat.pair_eq_of_unpair_eq he
  let r := P.stride * (j + 1)
  let I := (List.range r).filter fun t => (code / k).testBit t
  have hsmall :
      (if code / k < 2 ^ r ∧ I.length ≤ P.depth then r
        else P.stride * (j + code + 1)) < R := by
    simpa only [CauchyRankParams.geometryAt, he] using hs
  have hstride : 1 ≤ P.stride := hP.1
  have hbase : j + 1 ≤ r := by
    dsimp [r]
    exact Nat.le_mul_of_pos_left _ hstride
  have hb : j ≤ T ∧ code ≤ T := by
    split at hsmall
    · rename_i hl
      have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hm : code % k < k := Nat.mod_lt _ hk
      have hd : code % k + k * (code / k) = code := Nat.mod_add_div _ _
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hsmall.le
      have hprod := Nat.mul_le_mul_left k (show code / k + 1 ≤ 2 ^ R by omega)
      rw [mul_add, mul_one] at hprod
      have hcode : code ≤ k * 2 ^ R := by omega
      exact ⟨(show j ≤ R by omega).trans (le_max_left _ _), hcode.trans (le_max_right _ _)⟩
    · have hwide : j + code + 1 ≤ P.stride * (j + code + 1) :=
        Nat.le_mul_of_pos_left _ hstride
      exact ⟨(show j ≤ R by omega).trans (le_max_left _ _),
        (show code ≤ R by omega).trans (le_max_left _ _)⟩
  have hBound : i ≤ T * T + T + T := by
    rw [← hpair, Nat.pair]
    split
    · have hm := Nat.mul_le_mul hb.2 hb.2
      omega
    · have hm := Nat.mul_le_mul hb.1 hb.1
      omega
  exact (not_le_of_gt hi) hBound

end CatalanCore.Uniform.Content.Generic.UR.Copied
