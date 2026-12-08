module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Geometry
public import CatalanCore.Uniform.Decay.Machine.Gas.Curve
public import CatalanCore.Uniform.Decay.Machine.TrialBall

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas CatalanCore.Decay.SignedEnergy
  CatalanCore.Decay.ComplexEnergy

instance lowner_nSp_neZero (D : ClassDRationalDesign) : NeZero (ep D).nSp := by
  change NeZero 1
  infer_instance
instance lowner_nPl_neZero (D : ClassDRationalDesign) : NeZero (ep D).nPl := by
  change NeZero 1
  infer_instance
instance lowner_species_subsingleton (D : ClassDRationalDesign) : Subsingleton (Fin (ep D).nSp) := by
  change Subsingleton (Fin 1)
  infer_instance
instance lowner_planes_subsingleton (D : ClassDRationalDesign) : Subsingleton (Fin (ep D).nPl) := by
  change Subsingleton (Fin 1)
  infer_instance

/-- The common real field on every valid coset; the probe term includes its endpoints. -/
noncomputable def siteField (D : ClassDRationalDesign) (C : Curve (ep D)) (ρ : ℝ) (t : ℝ) : ℝ :=
  ((atomField D).potential (t : ℂ)).re + ρ * (ep D).probeInd 0 ((t : ℂ),0,0) -
    2 * potC (C.plane 0 0) (t : ℂ)

theorem field_at_coset (D : ClassDRationalDesign) (C : Curve (ep D)) (ρ : ℝ)
    (c : Fin ((ep D).species 0).cosets.length) (t : ℝ) :
    fieldPhi (X := fun _ => Site) ((ep D).gasA ρ) (ep D).chargeR (ep D).chargeR C.plane (ep D).image
      0 ((t : ℂ),c.val,0) = siteField D C ρ t := by
  let cs := ((ep D).species 0).cosets.get c
  have hget : ((ep D).species 0).cosets[c.val]? = some cs := by
    rw [List.getElem?_eq_getElem c.isLt]
    rfl
  have hmem : cs ∈ helperCosets D ++ probeCosets D := List.get_mem _ _
  have hA := coset_atomField D cs hmem
  simp only [fieldPhi,EP.gasA,hget,hA,chargeR_eq_one,image_eq_fst,trialPot,one_mul,siteField]
  rw [Fintype.sum_subsingleton _ (0 : Fin (ep D).nPl), Fintype.sum_subsingleton _ (0 : Fin (ep D).nSp)]
  rfl

/-- The capacity integral appearing in the deficit condition. -/
noncomputable def capacityDeficit (D : ClassDRationalDesign) (C : Curve (ep D)) (ρ : ℝ) : ℝ :=
  ((capacity D).map fun p => (p.dens : ℝ) *
    ∫ t in p.lo.val C.pt..p.hi.val C.pt, max (C.ℓ 0 - siteField D C ρ t) 0).sum

/-- The charge potential needs no support exclusions under BallMajA. -/
theorem continuous_charge_potential (D : ClassDRationalDesign) (C : Curve (ep D))
    {b A α : ℝ} (h : BallMajA (C.plane 0 0) b A α) :
    Continuous (fun t : ℝ => potC (C.plane 0 0) (t : ℂ)) :=
  (BallMajA.continuous_potC h).comp Complex.continuous_ofReal

/-- Continuity of the non-probe field follows from atom-field continuity and BallMajA.
The probe indicator is deliberately kept separate, since it can jump at support endpoints. -/
theorem continuous_nonprobe_field (D : ClassDRationalDesign) (C : Curve (ep D))
    (ha : Continuous (fun t : ℝ => ((atomField D).potential (t : ℂ)).re))
    {b A α : ℝ} (h : BallMajA (C.plane 0 0) b A α) : Continuous (siteField D C 0) := by
  change Continuous (fun t : ℝ => ((atomField D).potential (t : ℂ)).re +
    0 * (ep D).probeInd 0 ((t : ℂ),0,0) - 2 * potC (C.plane 0 0) (t : ℂ))
  simpa only [zero_mul,add_zero,Pi.sub_def] using ha.sub ((continuous_charge_potential D C h).const_mul 2)

#print axioms field_at_coset
#print axioms continuous_charge_potential
end CatalanCore.Uniform.Decay.Machine.Lowner




