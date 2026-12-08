module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Carrier
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Design

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore.Uniform.Content.Shape
open scoped BigOperators

/-- Reuse the existing arithmetic carrier, with the same proof data as the
public measure consumer. No parallel family or scale is introduced. -/
noncomputable abbrev orderOneDesign (F : TranslatedArmDesign) (h : ArmOrderOneCarrierData F) :
    ClassDRationalDesign := armRationalCarrier F h.covers h.lattice

 theorem orderOneDesign_family (F : TranslatedArmDesign) (h : ArmOrderOneCarrierData F) :
    (orderOneDesign F h).familyOf=(armOrderOneCarrier F h).familyOf := rfl

 theorem orderOneDesign_scale (F : TranslatedArmDesign) (h : ArmOrderOneCarrierData F) :
    (orderOneDesign F h).toClassDDesign.nativeScale=(armOrderOneCarrier F h).nativeScale := rfl

/-- One curve-to-decay interface for every row, allowing arbitrary real rates. -/
structure SolvingCurve (D : ClassDRationalDesign) (rate rho : ℝ) where
  C : Curve (ep D)
  x : ℝ
  frame : C.pt=resolve D x
  allowed : AllowedContour D C.pt (C.Γ 0)
  solves : C.Solves rho 1 (countError D)
  rate_le : rate≤C.D

 theorem SolvingCurve.scaledDecay {D : ClassDRationalDesign} {rate rho : ℝ}
    (P : SolvingCurve D rate rho) : HasScaledDecayD D.familyOf D.toClassDDesign.nativeScale 2 rate rho :=
  Row2.Root.curve_scaledDecay D P.C P.x rho rate P.frame P.allowed P.solves P.rate_le

 theorem SolvingCurve.positiveDecay {D : ClassDRationalDesign} {rate rho : ℝ}
    (P : SolvingCurve D rate rho) :
    HasScaledDecayD (classDPositiveFamily D.toClassDDesign) D.toClassDDesign.nativeScale 2 rate rho :=
  Row2.Root.scaledDecay_positive D.toClassDDesign P.scaledDecay

/-- Changing only the named target constants does not alter a curve datum. -/
noncomputable def retarget {E : EP} (C : Curve E) (t : Targets) : Curve {E with targets:=t} :=
  ⟨C.σ,C.finite,C.u,C.ℓ,C.Γ,C.pt,C.dd⟩

set_option backward.isDefEq.respectTransparency false in
 theorem retarget_solves {E : EP} (C : Curve E) (t : Targets) (rho alpha CN : ℝ) :
    (retarget C t).Solves rho alpha CN ↔ C.Solves rho alpha CN := by
  have hPr : ({E with targets:=t}).probeInd=E.probeInd := by
    funext k x
    cases hp : E.probe with
    | none => simp only [EP.probeInd,hp]
    | some P =>
      simp only [EP.probeInd,hp]

  have hA : ({E with targets:=t}).gasA rho=E.gasA rho := by
    funext k x
    simp only [EP.gasA,hPr]
  have hQ : ({E with targets:=t}).chargeR=E.chargeR := rfl
  have hP : (retarget C t).plane=C.plane := rfl
  have hpt : (retarget C t).pt=C.pt := rfl
  have hl : (retarget C t).ℓ=C.ℓ := rfl
  have hdd : (retarget C t).dd=C.dd := rfl
  have hI : ({E with targets:=t}).image=E.image := rfl
  have hS (n : ℕ) (k : Fin E.nSp) : ({E with targets:=t}).sites C.pt n k=E.sites C.pt n k := rfl
  have hCS (n : ℕ) (k : Fin E.nSp) : ({E with targets:=t}).confSites C.pt n k=E.confSites C.pt n k := rfl
  constructor <;> intro h
  all_goals exact ⟨⟨h.equations.mass,h.equations.gauss,h.equations.infinity⟩,h.inequality,
    ⟨h.regular.integrable,h.regular.continuous,h.regular.ball,h.regular.tails,
      h.regular.sites,(by simpa only [hA,hQ,hP,hI,hpt,hl,hdd,hS,hCS] using h.regular.deficit),h.regular.apart⟩⟩
 theorem retarget_rate {E : EP} (C : Curve E) (t : Targets) : (retarget C t).D=C.D := rfl

/-- All descriptor rows retain the exact alternating blocks. -/
theorem descriptor_blocks (F : TranslatedArmDesign) (hc : F.Covers) (hl : ArmCarrierLattice F) :
    (armRationalCarrier F hc hl).blocks=
      altGeom (2*armModeRankSuffix (armCarrierMode F)) (armCarrierSuffix_pos hc) := rfl

 theorem descriptor_mass (F : TranslatedArmDesign) (hc : F.Covers) (hl : ArmCarrierLattice F) :
    (armRationalCarrier F hc hl).blocks.totalMass=1+armModeRankSuffix (armCarrierMode F) := by
  rw [descriptor_blocks]
  norm_num [BlockGeom.totalMass,BlockGeom.gamma,BlockGeom.beta,altGeom,single_mass,
    PeriodicBlock.mass,commonB,rowB]
  <;> ring

/-- Each collected term remains an arm, including repeated physical offsets. -/
theorem descriptor_pole (F : TranslatedArmDesign) (hc : F.Covers) (hl : ArmCarrierLattice F)
    (j : Fin F.collectedTerms.length) :
    ((armRationalCarrier F hc hl).pole j).offset=(armCarrierTerm F j).1 ∧
    ((armRationalCarrier F hc hl).pole j).order=(armCarrierTerm F j).2.1 ∧
    ((armRationalCarrier F hc hl).pole j).weight=(armCarrierTerm F j).2.2 ∧
    ((armRationalCarrier F hc hl).pole j).headRate=armModeRankMove (armCarrierMode F) (armCarrierTerm F j).1 ∧
    ((armRationalCarrier F hc hl).pole j).headError=0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms SolvingCurve.positiveDecay
#print axioms retarget_solves
#print axioms descriptor_mass
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows









