module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointModelLabels
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilySheetLimits
public import CatalanCore.Uniform.Root.G239.Curve.Loop.IdentificationBoundary
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set Filter Topology

theorem sheetDivided_root_away (t : NodeParameter) (k : Fin 4) (hk : k=0 ∨ k=3)
    (input : RootInput) (htrans : input.transformed=true) (s : ℝ)
    (hs : s∈Ioo (0:ℝ) 1) (hne : s≠1/2) :
    Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) (sheetDivided t k s)
      (pathRootCoefficients input (familyData t) s)=0 := by
  have hp := pathRoot_physical_identity input (familyData t) (familyData_nodes t) s (sheetDivided t k s)
  simp only [htrans,↓reduceIte] at hp
  rw [← sheetDivided_identity t k hk s] at hp
  have hr := (familyPrepared t).sheets.quartic k (cubicPath (familyData t).w s)
    (cubicPath_im_pos (familyData t).w (familyData_im t) s hs)
  rw [familyPrepared_data] at hr
  rw [hr] at hp
  have hn : ((s-1/2:ℝ):ℂ)≠0 := by exact_mod_cast (sub_ne_zero.mpr hne)
  exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero 2 hn)

theorem transformed_model_identifies (t : NodeParameter) (k : Fin 4) (hk : k=0 ∨ k=3)
    (input : RootInput) (htrans : input.transformed=true) (M : PathRootModel t input)
    (hend : (familyPrepared t).y k (cubicPath (familyData t).w 1)=
      (familyData t).yw+((1-1/2:ℝ):ℂ)*M.value 1) :
    ∀ s∈Ioo (0:ℝ) 1, (familyPrepared t).y k (cubicPath (familyData t).w s)=
      (familyData t).yw+((s-1/2:ℝ):ℂ)*M.value s := by
  have he1 := sheetDivided_identity t k hk 1
  have hq1 : sheetDivided t k 1=M.value 1 :=
    mul_left_cancel₀ (by norm_num : ((1-1/2:ℝ):ℂ)≠0) (add_left_cancel (he1.symm.trans hend))
  have hlim := sheetDivided_limit_one t k
  rw [hq1] at hlim
  have he := sheet_eq_from_right_boundary_except
    (fun s z => Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) z
      (pathRootCoefficients input (familyData t) s))
    (inputFunction input.approximation) M.value (sheetDivided t k)
    (1/(input.radiusDenominator:ℝ)) (1/2) (by norm_num)
    (inputFunction_continuous input.approximation) M.continuous (sheetDivided_continuousOn t k)
    hlim M.close (fun s hs hn => sheetDivided_root_away t k hk input htrans s hs hn)
    (fun s hs z hz hd => M.unique s hs z hz hd)
  intro s hs
  rw [sheetDivided_identity t k hk s,he s hs]

theorem ordinary_model_identifies (t : NodeParameter) (M : PathRootModel t oneRoot)
    (hend : (familyPrepared t).y 1 (cubicPath (familyData t).w 1)=M.value 1) :
    ∀ s∈Ioo (0:ℝ) 1, (familyPrepared t).y 1 (cubicPath (familyData t).w s)=M.value s := by
  have hlim := sheet_path_limit_one_path t 1
  rw [hend] at hlim
  apply sheet_eq_from_right_boundary_except
    (fun s z => Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) z
      (pathRootCoefficients oneRoot (familyData t) s))
    (inputFunction oneRoot.approximation) M.value
    (fun s => (familyPrepared t).y 1 (cubicPath (familyData t).w s))
    (1/(oneRoot.radiusDenominator:ℝ)) (1/2) (by norm_num)
    (inputFunction_continuous _) M.continuous (sheet_path_continuousOn t 1) hlim M.close ?_
    (fun s hs z hz hd => M.unique s hs z hz hd)
  intro s hs hn
  have hp := pathRoot_physical_identity oneRoot (familyData t) (familyData_nodes t) s
    ((familyPrepared t).y 1 (cubicPath (familyData t).w s))
  change (familyData t).G ((familyPrepared t).y 1 (cubicPath (familyData t).w s))
    (cubicPath (familyData t).w s)=1*Program.horner _ _ _ at hp
  rw [one_mul] at hp
  rw [← hp]
  have hr := (familyPrepared t).sheets.quartic 1 (cubicPath (familyData t).w s)
    (cubicPath_im_pos (familyData t).w (familyData_im t) s hs)
  rw [familyPrepared_data] at hr
  exact hr

theorem models_sheet_identification (t : NodeParameter) (M0 : PathRootModel t zeroRoot)
    (M1 : PathRootModel t oneRoot) (M3 : PathRootModel t threeRoot) :
    ∀ s∈Ioo (0:ℝ) 1,
      (familyPrepared t).y 0 (cubicPath (familyData t).w s)=
        (familyData t).yw+((s-1/2:ℝ):ℂ)*M0.value s ∧
      (familyPrepared t).y 1 (cubicPath (familyData t).w s)=M1.value s ∧
      (familyPrepared t).y 3 (cubicPath (familyData t).w s)=
        (familyData t).yw+((s-1/2:ℝ):ℂ)*M3.value s := by
  obtain ⟨h0,h1,h3⟩ := models_endpoint_labels t M0 M1 M3
  have he0 := transformed_model_identifies t 0 (Or.inl rfl) zeroRoot rfl M0 h0
  have he1 := ordinary_model_identifies t M1 h1
  have he3 := transformed_model_identifies t 3 (Or.inr rfl) threeRoot rfl M3 h3
  exact fun s hs => ⟨he0 s hs,he1 s hs,he3 s hs⟩

theorem models_one_closed (t : NodeParameter) (M0 : PathRootModel t zeroRoot)
    (M1 : PathRootModel t oneRoot) (M3 : PathRootModel t threeRoot) :
    ∀ s∈Icc (0:ℝ) 1, (familyPrepared t).y 1 (cubicPath (familyData t).w s)=M1.value s := by
  have hI (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) := (models_sheet_identification t M0 M1 M3 s hs).2.1
  have hzero : (familyPrepared t).y 1 (cubicPath (familyData t).w 0)=M1.value 0 := by
    have hlim := sheet_path_limit_zero t 1
    have hM := (M1.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    have he : M1.value=ᶠ[𝓝[>] (0:ℝ)] (fun s => (familyPrepared t).y 1 (cubicPath (familyData t).w s)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hs
      exact (hI s hs).symm
    exact tendsto_nhds_unique hlim (hM.congr' he)
  intro s hs
  by_cases h0 : s=0
  · simpa only [h0] using hzero
  by_cases h1 : s=1
  · simpa only [h1] using (models_endpoint_labels t M0 M1 M3).2.1
  exact hI s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩

#print axioms models_sheet_identification
#print axioms models_one_closed
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
