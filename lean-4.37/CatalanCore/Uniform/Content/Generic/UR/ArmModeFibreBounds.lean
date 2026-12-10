module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedFormulaRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeIntegral
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private def armModeFibreIndices (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List (ℕ × LownerFormulaIndex) :=
  (List.range (armConductor D)).flatMap fun u =>
    let a := lownerArmClass D M u
    (lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []).map fun i => (u, i)

private theorem armModeFibreIndices_mem (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {u : ℕ} {i : LownerFormulaIndex} (hu : u < armConductor D)
    (hi : i ∈ lownerLiveIndices (lownerArmClass D M u).lowerEnd (lownerArmClass D M u).upperEnd
      (lownerArmClass D M u).cuts []) :
    (u, i) ∈ armModeFibreIndices D M :=
  List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_map.mpr ⟨i, hi, rfl⟩⟩

private def armModeFibreLayers (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List (ArmFibreClass × ArmCountedLevel) :=
  (armModeFibreIndices D M).flatMap fun (u, i) =>
    let a := lownerArmClass D M u
    i.groups.windows.flatMap fun w =>
      (List.range 2).flatMap fun b =>
        (armIndexCandidateLevels a i).map fun level => (armCountedWindowFibre a i w b, level)

private def armModeWindowDigits (D : TranslatedArmDesign) (M : TranslatedArmMode) : List LownerDigit :=
  (armModeFibreIndices D M).flatMap fun (u, i) =>
    let a := lownerArmClass D M u
    i.groups.windows.flatMap fun w =>
      (List.range a.periods).map (armCountedWindowDigit i w a.periods a.prefixes)

/-- The scale-independent height, score and error bounds for all admitted
unit classes, stored windows, and actual counted levels of one mode. -/
structure ArmModeFibreBounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (H B C : ℕ) : Prop where
  prime_two : 2 < H
  entryHeight : armModePrimeEnd D M < H
  periods : ∀ u < armConductor D, (lownerArmClass D M u).periods < H
  all : ∀ u < armConductor D, let a := lownerArmClass D M u
    ∀ i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts [],
      armClassWindowError D i B ≤ C ∧
        ∀ w ∈ i.groups.windows,
          (∀ j < a.periods,
            let digits := armCountedWindowDigit i w a.periods a.prefixes j
            digits.value.den < H ∧ digits.derivative.den < H) ∧
          ∀ b : ℕ, ∀ level ∈ armIndexCandidateLevels a i,
            let A := armCountedWindowFibre a i w b
            armFibreClassHeight A level < H ∧ armFibreCandidateCount A level ≤ B

theorem armModeFibreBounds_exists (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    ∃ H B C : ℕ, ArmModeFibreBounds D M H B C := by
  let indices := armModeFibreIndices D M
  let layers := armModeFibreLayers D M
  let digits := armModeWindowDigits D M
  let period := (List.range (armConductor D)).map (fun u => (lownerArmClass D M u).periods)
  let hts := layers.map (fun (A, level) => armFibreClassHeight A level)
  let dns := digits.map (fun d => max d.value.den d.derivative.den)
  let vals := 2 :: armModePrimeEnd D M :: (period ++ (hts ++ dns))
  let H := vals.foldr max 0 + 1
  let B := (layers.map (fun (A, level) => armFibreCandidateCount A level)).foldr max 0
  let C := (indices.map (fun (_, i) => armClassWindowError D i B)).foldr max 0
  have hH (v : ℕ) (hv : v ∈ vals) : v < H :=
    Nat.lt_succ_of_le (HOL.le_foldr_max hv)
  refine ⟨H, B, C, hH _ List.mem_cons_self, hH _ (List.mem_cons_of_mem _ List.mem_cons_self),
    ?_, ?_⟩
  · intro u hu
    apply hH
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
    exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
  · intro u hu
    dsimp only
    intro i hi
    let a := lownerArmClass D M u
    have hI : (u, i) ∈ indices := armModeFibreIndices_mem D M hu hi
    have hc : armClassWindowError D i B ≤ C :=
      HOL.le_foldr_max (List.mem_map.mpr ⟨(u, i), hI, rfl⟩)
    refine ⟨hc, ?_⟩
    intro w hw
    constructor
    · intro j hj
      let d := armCountedWindowDigit i w a.periods a.prefixes j
      have hd : d ∈ digits :=
        List.mem_flatMap.mpr ⟨(u, i), hI, List.mem_flatMap.mpr ⟨w, hw,
          List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩⟩
      have hv : max d.value.den d.derivative.den ∈ vals := by
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
        exact List.mem_append_right _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
      exact ⟨(le_max_left _ _).trans_lt (hH _ hv), (le_max_right _ _).trans_lt (hH _ hv)⟩
    · intro b level hl
      let A := armCountedWindowFibre a i w b
      let A' := armCountedWindowFibre a i w (b % 2)
      have he : A = A' := armCountedWindowFibre_parity _ _ _ (Nat.mod_mod _ _).symm
      have hL : (A', level) ∈ layers :=
        List.mem_flatMap.mpr ⟨(u, i), hI, List.mem_flatMap.mpr ⟨w, hw,
          List.mem_flatMap.mpr ⟨b % 2, List.mem_range.mpr (Nat.mod_lt _ (by decide)),
            List.mem_map.mpr ⟨level, hl, rfl⟩⟩⟩⟩
      have hAt : armFibreClassHeight A' level ∈ vals := by
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(A', level), hL, rfl⟩)
      have hBt : armFibreCandidateCount A' level ≤ B :=
        HOL.le_foldr_max (List.mem_map.mpr ⟨(A', level), hL, rfl⟩)
      change armFibreClassHeight A level < H ∧ armFibreCandidateCount A level ≤ B
      rw [he]
      exact ⟨hH _ hAt, hBt⟩

/-- The fixed square cutoff exceeds all static fibre heights uniformly in
the admitted rank, including the parity and the rational denominators. -/
theorem armModeFibreBounds_at_prime (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {H B C n p : ℕ} (hb : ArmModeFibreBounds D M H B C) (hn : 0 < n)
    (hCut : H ^ 2 * n < p ^ 2) :
    2 < p ∧ (armModePrimeEnd D M) ^ 2 * n < p ^ 2 ∧ H < p := by
  have hpH : H < p := by
    by_contra! h
    exact ((Nat.le_mul_of_pos_right _ hn).trans_lt hCut).not_ge (Nat.pow_le_pow_left h 2)
  exact ⟨hb.prime_two.trans hpH,
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hb.entryHeight.le 2)).trans_lt hCut, hpH⟩

#print axioms armModeFibreBounds_exists
#print axioms armModeFibreBounds_at_prime

end CatalanCore.Uniform.Content.Generic.UR
