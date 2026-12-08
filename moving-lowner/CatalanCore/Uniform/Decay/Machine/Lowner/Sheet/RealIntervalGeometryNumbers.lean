module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
noncomputable def numbersIntervalSet {D : ClassDRationalDesign} (n : Numbers D) : Finset (ℝ × ℝ) := by
  classical
  exact (n.gapPairs ++ n.intervals).toFinset
 theorem numbersInterval_mem {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ} :
    iv ∈ numbersIntervalSet n ↔ iv ∈ n.gapPairs ∨ iv ∈ n.intervals := by
  classical
  simp [numbersIntervalSet]
 theorem numbersInterval_ends {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    iv.val.1 ∈ Band.densityCuts n.data n.J ∧ iv.val.2 ∈ Band.densityCuts n.data n.J := by
  rcases (numbersInterval_mem n).mp iv.property with hi | hi
  · exact n.gap_pair_ends hi
  · exact n.band_pair_ends hi
 theorem numbersInterval_no_cuts {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    ∀ q ∈ Band.densityCuts n.data n.J, q ≤ iv.val.1 ∨ iv.val.2 ≤ q := by
  rcases (numbersInterval_mem n).mp iv.property with hi | hi
  · exact (n.gap_pair_properties hi).2.1
  · exact n.band_no_interior_cuts hi
noncomputable def numbersIntervalSystem {D : ClassDRationalDesign} (n : Numbers D)
    (L : numbersIntervalSet n → AnalyticLeg) (h : numbersIntervalSet n → ℂ → ℂ)
    (hh : ∀ i, DifferentiableOn ℂ (h i) (L i).W)
    (hstart : ∀ i, (L i).γ 0 = (i.val.1 : ℂ))
    (hfinish : ∀ i, (L i).γ 1 = (i.val.2 : ℂ))
    (hrange : ∀ i z, z ∈ (L i).range → z.im = 0 ∧ z.re ∈ Icc i.val.1 i.val.2)
    (harc : ∀ i z, z ∈ (L i).arc → z.im = 0 ∧ z.re ∈ Ioo i.val.1 i.val.2) : LegSystem (numbersIntervalSet n) :=
  intervalLegSystem (Band.densityCuts n.data n.J) Subtype.val Subtype.val_injective
    (numbersInterval_ends n) (numbersInterval_no_cuts n) L h hh hstart hfinish hrange harc
 theorem numbersIntervalSystem_J {D : ClassDRationalDesign} (n : Numbers D)
    (L h hh hstart hfinish hrange harc) :
    (n.J : ℂ) ∈ (numbersIntervalSystem n L h hh hstart hfinish hrange harc).Sg := by
  exact ⟨n.J,by simp [Band.densityCuts],rfl⟩
 theorem numbersIntervalSystem_supp_real {D : ClassDRationalDesign} (n : Numbers D)
    (L h hh hstart hfinish hrange harc) {z : ℂ}
    (hz : z ∈ (numbersIntervalSystem n L h hh hstart hfinish hrange harc).supp) : z.im = 0 :=
  intervalLegSystem_supp_real _ _ _ _ _ _ _ _ _ _ _ _ hz
#print axioms numbersIntervalSystem
#print axioms numbersIntervalSystem_J
end CatalanCore.Uniform.Decay.Machine.LownerSheet
