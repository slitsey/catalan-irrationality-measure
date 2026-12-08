module

public import CatalanCore.Uniform.Content.Generic.UR.LownerRankCopied
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.Covers

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied CatalanCore.Uniform.Content.Generic.HOL Filter

def _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmMode.holGeometry
    (M : TranslatedArmMode) : List (String × Param) :=
  [("type", .str "alternating"), ("a", .rat M.suffix), ("translated_jets", .bool true),
   ("arm_moves", .dict (M.armMoves.map fun g => (toString g.1, .rat g.2)))]

/-- The Cauchy scheme of a translated arm: HOL's own C5 descriptor (terms r = (s, m, c), collected,
and the first mode's geometry). Further modes and the rank calendar go in open slots; for a
single-mode design (every class D root) the geometry is exactly HOL's. -/
def _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.rankScheme (D : TranslatedArmDesign) : CauchyScheme :=
  ⟨D.collectedTerms,
    ((D.modes.head?.map TranslatedArmMode.holGeometry).getD []) ++
      [("modes", .list (D.modes.drop 1 |>.map fun M => .dict M.holGeometry)),
       ("stride", .int D.stride), ("depth", .int D.depth)]⟩

/-- One rank mode per design mode, with the move of each collected term's shift. -/
def _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.rankMode (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    CauchyRankMode :=
  { suffixRatio := armModeRankSuffix M
    extraSuffix := 0
    armMoves := D.collectedTerms.map fun t => armModeRankMove M t.1 }

def _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.rankParams (D : TranslatedArmDesign) : CauchyRankParams :=
  { stride := D.stride, depth := D.depth, modes := D.modes.map D.rankMode }

/-- CL03(a): the descriptor's own guard supplies both existing rank-law guards. -/
theorem _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.rank_covers
    (D : TranslatedArmDesign) (hD : D.Covers) :
    (HolDescription.cauchy D.rankScheme).Covers ∧ D.rankParams.Covers D.rankScheme := by
  refine ⟨⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
  · intro t ht
    exact (hD.2.2.2.1 t ht).2.2.1
  · refine ⟨?_, ?_⟩
    · cases hm : D.modes with
      | nil => exact (hD.2.2.1 hm).elim
      | cons M Ms =>
        simp [TranslatedArmDesign.rankScheme, hm, TranslatedArmMode.holGeometry,
          FrameGeometry.ofParams, lookupParam, Param.toRat?]
    · intro t ht _ hn
      exact (not_le_of_gt (hD.2.2.2.1 t ht).1) hn.2
  · refine ⟨hD.1, ?_, ?_, ?_⟩
    · cases hm : D.modes with
      | nil => exact (hD.2.2.1 hm).elim
      | cons M Ms => simp [TranslatedArmDesign.rankParams, hm]
    · intro R hR
      obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hR
      have hm := hD.2.2.2.2.2 M hM
      refine ⟨(armModeRankSuffix_pos M hm).le, ?_, ?_⟩
      · simp [TranslatedArmDesign.rankMode, TranslatedArmDesign.rankScheme]
      · intro q hq
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
        exact armModeRankMove_nonneg M hm t.1
    · intro t ht
      have hh := hD.2.2.2.1 t ht
      exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

private theorem selected_mode (D : TranslatedArmDesign) (hD : D.Covers) (i : ℕ) :
    ∃ M ∈ D.modes,
      D.rankParams.mode (D.rankParams.geometryAt i).mode = D.rankMode M := by
  have hlen : 0 < D.modes.length := List.length_pos_iff.mpr hD.2.2.1
  have hlt : (D.rankParams.geometryAt i).mode < D.modes.length := by
    simpa only [CauchyRankParams.geometryAt, TranslatedArmDesign.rankParams,
      List.length_map, max_eq_right (show 1 ≤ D.modes.length from hlen)] using
      Nat.mod_lt (Nat.unpair i).2 hlen
  let M := D.modes[(D.rankParams.geometryAt i).mode]
  refine ⟨M, List.getElem_mem _, ?_⟩
  change ((D.modes.map D.rankMode)[(D.rankParams.geometryAt i).mode]?).getD default = _
  rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
  rfl

private theorem selected_move (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (mode r : ℕ) (hm : D.rankParams.mode mode = D.rankMode M)
    {t : ℚ × ℕ × ℚ} {j : ℕ} (ht : (t, j) ∈ D.collectedTerms.zipIdx) :
    D.rankParams.move r mode j = armModeMoveAt M r t.1 := by
  have hj : D.collectedTerms[j]? = some t := List.mem_zipIdx_iff_getElem?.mp ht
  simp only [CauchyRankParams.move, hm, TranslatedArmDesign.rankMode,
    List.getElem?_map, hj, Option.map_some, Option.getD_some, armModeMoveAt]

private theorem selected_terms (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (mode r : ℕ) (hm : D.rankParams.mode mode = D.rankMode M) :
    D.rankParams.termsAt D.rankScheme r mode = armModeTermsAt D M r := by
  unfold CauchyRankParams.termsAt armModeTermsAt
  change D.collectedTerms.zipIdx.map _ = D.collectedTerms.map _
  calc
    _ = D.collectedTerms.zipIdx.map
        (fun (t, _) => (t.1 + (armModeMoveAt M r t.1 : ℚ), t.2)) := by
      apply List.map_congr_left
      rintro ⟨t, j⟩ ht
      dsimp only
      rw [selected_move D M mode r hm ht]
    _ = _ := by
      change D.collectedTerms.zipIdx.map
        ((fun t : ℚ × ℕ × ℚ => (t.1 + (armModeMoveAt M r t.1 : ℚ), t.2)) ∘ Prod.fst) = _
      rw [← List.map_map, List.zipIdx_map_fst]

private theorem selected_offset (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (mode r : ℕ) (hm : D.rankParams.mode mode = D.rankMode M) :
    D.rankParams.e0At D.rankScheme r mode = armModeOffsetAt D M r := by
  unfold CauchyRankParams.e0At armModeOffsetAt
  change (D.collectedTerms.zipIdx.map _).sum = (D.collectedTerms.map _).sum
  congr 1
  calc
    _ = D.collectedTerms.zipIdx.map (fun (t, _) =>
        (t.2.1 : ℚ) * t.2.2 * ((List.range (armModeMoveAt M r t.1)).map fun j =>
          ((t.1 + (j : ℚ)) ^ (t.2.1 + 1))⁻¹).sum) := by
      apply List.map_congr_left
      rintro ⟨t, j⟩ ht
      dsimp only
      rw [selected_move D M mode r hm ht]
      apply congrArg (fun q : ℚ => (t.2.1 : ℚ) * t.2.2 * q)
      change (∑ v ∈ Finset.range (armModeMoveAt M r t.1),
          ((t.1 + (v : ℚ)) ^ (t.2.1 + 1))⁻¹) =
        (((List.range (armModeMoveAt M r t.1)).flatMap fun v : ℕ => [(v : ℚ)]).map
          fun v : ℚ => ((t.1 + v) ^ (t.2.1 + 1))⁻¹).sum
      rw [← List.map_eq_flatMap, List.map_map]
      simpa only [List.toFinset_range, Function.comp_def] using
        (List.sum_toFinset (fun v : ℕ => ((t.1 + (v : ℚ)) ^ (t.2.1 + 1))⁻¹)
          List.nodup_range)
    _ = _ := by
      change D.collectedTerms.zipIdx.map
        ((fun t : ℚ × ℕ × ℚ => (t.2.1 : ℚ) * t.2.2 *
          ((List.range (armModeMoveAt M r t.1)).map fun j =>
            ((t.1 + (j : ℚ)) ^ (t.2.1 + 1))⁻¹).sum) ∘ Prod.fst) = _
      rw [← List.map_map, List.zipIdx_map_fst]

/-- CL03(b): exact native-frame identification, with the selected mode and deletions retained. -/
theorem _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.rank_frame
    (D : TranslatedArmDesign) (hD : D.Covers) (i : ℕ)
    {K : Type*} [Field K] (x : K) :
    let g : CauchyRankGeometry := D.rankParams.geometryAt i
    ∃ M ∈ D.modes, D.rankParams.mode g.mode = D.rankMode M ∧
      (RankCauchyScheme.ofTranslated D.rankScheme D.rankParams).frame i x =
        armNativeFrame D M g.commonRank g.deleted x := by
  obtain ⟨M, hM, hm⟩ := selected_mode D hD i
  refine ⟨M, hM, hm, ?_⟩
  change frameOfCell (RatData.ofTerms (D.rankParams.termsAt D.rankScheme
      (D.rankParams.geometryAt i).commonRank (D.rankParams.geometryAt i).mode))
      (x - (D.rankParams.e0At D.rankScheme (D.rankParams.geometryAt i).commonRank
        (D.rankParams.geometryAt i).mode : K))
      (D.rankParams.geometryAt i).commonRank (D.rankParams.geometryAt i).suffix
      (D.rankParams.geometryAt i).deleted = _
  rw [selected_terms D M _ _ hm, selected_offset D M _ _ hm]
  unfold armNativeFrame
  congr 1
  change (⌊(D.rankParams.mode (D.rankParams.geometryAt i).mode).suffixRatio *
    ((D.rankParams.geometryAt i).commonRank : ℚ)⌋₊ +
      (D.rankParams.mode (D.rankParams.geometryAt i).mode).extraSuffix) = _
  simp only [hm, TranslatedArmDesign.rankMode, add_zero, armModeSuffixAt]

/-- The scale_tendsto field of translatedLaw, before the law record is assembled. -/
theorem _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.rank_scale_tendsto
    (D : TranslatedArmDesign) (hD : D.Covers) :
    Tendsto (fun i => (D.rankParams.geometryAt i).commonRank) atTop atTop :=
  rankCauchy_scale_cofinal_of_translated D.rankScheme D.rankParams (D.rank_covers hD).2

#print axioms TranslatedArmDesign.rank_covers
#print axioms TranslatedArmDesign.rank_frame
#print axioms TranslatedArmDesign.rank_scale_tendsto

end CatalanCore.Uniform.Content.Generic.UR
