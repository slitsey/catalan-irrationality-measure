module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Planes
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDCarrier
@[expose] public section
set_option backward.dsimp.instances true
set_option backward.dsimp.proofs true
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

private theorem dependent_apply_eq {α : ℕ → Type} {β : Type} (f : ∀ n,α n → β)
    {m n : ℕ} (h : m=n) (a : α m) (b : α n) (hab : HEq a b) : f m a=f n b := by
  cases h
  cases hab
  rfl

/- The EP uses only the block geometry and pole orders; affine weights change its targets. -/
theorem affine_ep_weights (A : TranslatedArmAffineDesign) (T U : ℚ)
    (hT : A.PreservesSupport T) (hU : A.PreservesSupport U)
    (dT : ArmOrderOneCarrierData (A.specialize T))
    (dU : ArmOrderOneCarrierData (A.specialize U)) :
    {ep (orderOneDesign (A.specialize T) dT) with
      targets := (ep (orderOneDesign (A.specialize U) dU)).targets} =
      ep (orderOneDesign (A.specialize U) dU) := by
  let D := orderOneDesign (A.specialize T) dT
  let E := orderOneDesign (A.specialize U) dU
  have ht := A.collectedTerms_specialize T hT
  have hu := A.collectedTerms_specialize U hU
  have hn : D.poleCount=E.poleCount := by
    change (A.specialize T).collectedTerms.length=(A.specialize U).collectedTerms.length
    rw [ht,hu,List.length_map,List.length_map]
  have ho : HEq (helperGeometryData D) (helperGeometryData E) := by
    apply (Fin.heq_fun_iff hn).mpr
    intro j
    dsimp only [helperGeometryData,D,E,orderOneDesign,armRationalCarrier,armCarrierPole,armCarrierTerm,armCarrierTerm._proof_1]
    simp only [ht,hu,List.getElem_map]
    dsimp only [armCarrierMode,TranslatedArmAffineDesign.specialize]
  let H : (m : ℕ) → HelperGeometryData m → List Coset × PiecewiseMeasure := fun m v=>
    let J := KeptHelperData m v
    let e := Fintype.equivFin J
    (List.ofFn (fun h : Fin (Fintype.card J)=>
      {offset := 1/2+((e (e.symm h)).val:ℚ)/(2*(Fintype.card J+1)),
       support := [(.place (1+(e.symm h).1.val),.place (1+m+(e.symm h).1.val))],
       jetOrd := 0,fugacity := 1,atomField := atomField D,step := 1}),
     List.ofFn (fun h : Fin (Fintype.card J)=>
       {lo := .place (1+(e.symm h).1.val),hi := .place (1+m+(e.symm h).1.val),dens := 1}) ++
         frozenBlocks D.blocks.common 1)
  have hfield : atomField D=atomField E := rfl
  have hb : frozenBlocks D.blocks.common 1=frozenBlocks E.blocks.common 1 := rfl
  have hmodelD : H D.poleCount (helperGeometryData D)=(helperCosets D,capacity D) := rfl
  have hmodelE : H E.poleCount (helperGeometryData E)=(helperCosets E,capacity E) := by
    dsimp only [H,helperCosets,helperOffset,Helper,capacity]
    rw [hfield,hb]
  have hgrids : (helperCosets D,capacity D)=(helperCosets E,capacity E) := by
    rw [←hmodelD,←hmodelE]
    exact dependent_apply_eq H hn _ _ ho
  have hhelper := congrArg Prod.fst hgrids
  have hcap := congrArg Prod.snd hgrids
  change helperCosets D=helperCosets E at hhelper
  change capacity D=capacity E at hcap
  have hprobe : probeCosets D=probeCosets E := rfl
  have hfrozen : frozen D=frozen E := rfl
  have hmass : D.blocks.totalMass=E.blocks.totalMass := rfl
  change {ep D with targets:=(ep E).targets}=ep E
  simp only [ep,hhelper,hcap,hprobe,hfrozen,hmass]
  rfl

/- The crossing and limiting arm ends also ignore affine weights. -/
set_option backward.isDefEq.respectTransparency false in
 theorem affine_resolve_weights (A : TranslatedArmAffineDesign) (T U : ℚ)
    (hT : A.PreservesSupport T) (hU : A.PreservesSupport U)
    (dT : ArmOrderOneCarrierData (A.specialize T))
    (dU : ArmOrderOneCarrierData (A.specialize U)) :
    resolve (orderOneDesign (A.specialize T) dT) =
      resolve (orderOneDesign (A.specialize U) dU) := by
  have ht := A.collectedTerms_specialize T hT
  have hu := A.collectedTerms_specialize U hU
  unfold resolve
  dsimp only [orderOneDesign,armRationalCarrier,armCarrierPole,armCarrierTerm,armCarrierTerm._proof_1]
  simp only [ht,hu,List.length_map,List.getElem_map]
  dsimp only [armCarrierMode,TranslatedArmAffineDesign.specialize]

/- Clearance depends on physical offsets, and therefore is uniform in slope. -/
theorem affine_allowed_weights (A : TranslatedArmAffineDesign) (T U : ℚ)
    (hT : A.PreservesSupport T) (hU : A.PreservesSupport U)
    (dT : ArmOrderOneCarrierData (A.specialize T))
    (dU : ArmOrderOneCarrierData (A.specialize U)) (pt : ℕ → ℝ) (Γ : Contour) :
    AllowedContour (orderOneDesign (A.specialize T) dT) pt Γ ↔
      AllowedContour (orderOneDesign (A.specialize U) dU) pt Γ := by
  let D := orderOneDesign (A.specialize T) dT
  let E := orderOneDesign (A.specialize U) dU
  have ht := A.collectedTerms_specialize T hT
  have hu := A.collectedTerms_specialize U hU
  have hn : D.poleCount=E.poleCount := by
    change (A.specialize T).collectedTerms.length=(A.specialize U).collectedTerms.length
    rw [ht,hu,List.length_map,List.length_map]
  have ho : HEq (fun j : Fin D.poleCount=>(D.pole j).offset)
      (fun j : Fin E.poleCount=>(E.pole j).offset) := by
    apply (Fin.heq_fun_iff hn).mpr
    intro j
    dsimp only [D,E,orderOneDesign,armRationalCarrier,armCarrierPole,armCarrierTerm,armCarrierTerm._proof_1]
    simp only [ht,hu,List.getElem_map]
  have hfar : FarCrossing D (pt 0) ↔ FarCrossing E (pt 0) := by
    have h : ∀ (m n : ℕ) (hmn : m=n) (f : Fin m → ℚ) (g : Fin n → ℚ) (hfg : HEq f g),
        (∀ᶠ r : ℕ in Filter.atTop,∀ j : Fin m,∀ k : ℤ,(r:ℝ)⁻¹^3≤|pt 0-((k:ℝ)-(f j:ℝ))/r|) ↔
        (∀ᶠ r : ℕ in Filter.atTop,∀ j : Fin n,∀ k : ℤ,(r:ℝ)⁻¹^3≤|pt 0-((k:ℝ)-(g j:ℝ))/r|) := by
      intro m n hmn f g hfg
      cases hmn
      cases hfg
      rfl
    exact h _ _ hn _ _ ho
  exact and_congr_right (fun _=>and_congr_left (fun _=>hfar))

 theorem affine_countError_weights (A : TranslatedArmAffineDesign) (T U : ℚ)
    (dT : ArmOrderOneCarrierData (A.specialize T))
    (dU : ArmOrderOneCarrierData (A.specialize U)) :
    countError (orderOneDesign (A.specialize T) dT) =
      countError (orderOneDesign (A.specialize U) dU) := rfl

#print axioms affine_ep_weights
#print axioms affine_resolve_weights
#print axioms affine_allowed_weights
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows

