module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Affine
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

noncomputable def castCurve {E E' : EP} (h : E=E') (C : Curve E) : Curve E' := h ▸ C

 theorem castCurve_solves {E E' : EP} (h : E=E') (C : Curve E) (rho alpha CN : ℝ) :
    (castCurve h C).Solves rho alpha CN ↔ C.Solves rho alpha CN := by cases h;rfl

 theorem castCurve_rate {E E' : EP} (h : E=E') (C : Curve E) : (castCurve h C).D=C.D := by cases h;rfl

/-- Reuse every component of a one-species curve across equal analytic EPs. -/
noncomputable def copyOne {E E' : EP} (hE : E.nSp=1) (hE' : E'.nSp=1) (C : Curve E) : Curve E' :=
  let e : Fin E'.nSp → Fin E.nSp := Fin.cast (hE'.trans hE.symm)
  ⟨fun k=>C.σ (e k),fun k=>C.finite (e k),fun k=>C.u (e k),fun k=>C.ℓ (e k),
    fun k=>C.Γ (e k),C.pt,fun k=>C.dd (e k)⟩

 theorem castCurve_eq_copyOne {E E' : EP} (h : E=E') (hE : E.nSp=1) (hE' : E'.nSp=1)
    (C : Curve E) : castCurve h C=copyOne hE hE' C := by
  cases h
  rfl

noncomputable def rebaseCurve (D E : ClassDRationalDesign) (C : Curve (ep D)) : Curve (ep E) :=
  copyOne rfl rfl (retarget C (ep E).targets)

 theorem rebaseCurve_solves (D E : ClassDRationalDesign)
    (h : {ep D with targets:=(ep E).targets}=ep E) (C : Curve (ep D)) (rho alpha CN : ℝ) :
    (rebaseCurve D E C).Solves rho alpha CN ↔ C.Solves rho alpha CN := by
  rw [rebaseCurve,←castCurve_eq_copyOne h rfl rfl,castCurve_solves,retarget_solves]

 theorem rebaseCurve_rate (D E : ClassDRationalDesign)
    (h : {ep D with targets:=(ep E).targets}=ep E) (C : Curve (ep D)) :
    (rebaseCurve D E C).D=C.D := by
  rw [rebaseCurve,←castCurve_eq_copyOne h rfl rfl,castCurve_rate,retarget_rate]

noncomputable def SolvingCurve.rebase {D E : ClassDRationalDesign} {rate rho : ℝ}
    (P : SolvingCurve D rate rho)
    (hEP : {ep D with targets:=(ep E).targets}=ep E)
    (hframe : resolve D=resolve E)
    (hallowed : ∀ pt Γ,AllowedContour D pt Γ ↔ AllowedContour E pt Γ)
    (hcount : countError D=countError E) : SolvingCurve E rate rho where
  C := rebaseCurve D E P.C
  x := P.x
  frame := by change P.C.pt=resolve E P.x;rw [←hframe];exact P.frame
  allowed := (hallowed P.C.pt (P.C.Γ 0)).mp P.allowed
  solves := (rebaseCurve_solves D E hEP P.C rho 1 (countError E)).mpr (by simpa only [←hcount] using P.solves)
  rate_le := by rw [rebaseCurve_rate D E hEP];exact P.rate_le

/-- A single solving curve supplies every support-preserving affine slope. -/
noncomputable def affineSolvingCurve (A : TranslatedArmAffineDesign) (T U : ℚ)
    (hT : A.PreservesSupport T) (hU : A.PreservesSupport U)
    (dT : ArmOrderOneCarrierData (A.specialize T)) (dU : ArmOrderOneCarrierData (A.specialize U))
    {rate rho : ℝ} (P : SolvingCurve (orderOneDesign (A.specialize T) dT) rate rho) :
    SolvingCurve (orderOneDesign (A.specialize U) dU) rate rho :=
  P.rebase (affine_ep_weights A T U hT hU dT dU)
    (affine_resolve_weights A T U hT hU dT dU)
    (affine_allowed_weights A T U hT hU dT dU)
    (affine_countError_weights A T U dT dU)

#print axioms affineSolvingCurve
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
