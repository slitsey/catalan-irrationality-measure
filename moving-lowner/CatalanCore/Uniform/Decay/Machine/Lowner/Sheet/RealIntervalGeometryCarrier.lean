module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometryNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealNumbersMeasure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex MeasureTheory
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
 theorem numbersRealTotal_carrier {D : ClassDRationalDesign} (n : Numbers D) {K : Set ℂ}
    (hK : ∀ iv ∈ numbersIntervalSet n, Complex.ofReal '' Icc iv.1 iv.2 ⊆ K) :
    ∀ᵐ z ∂numbersRealTotal n, z ∈ K := by
  apply ae_add_measure_iff.mpr
  constructor
  · have hall : ∀ p ∈ n.gaps, ∀ᵐ z ∂intervalPieceMeasure p, z ∈ K := by
      intro p hp
      obtain ⟨iv,hi,rfl⟩ := List.mem_map.mp hp
      rw [intervalPiece_eq_realDensityMeasure]
      exact (realDensityMeasure_carrier _ _ _).mono (fun z hz =>
        hK iv ((numbersInterval_mem n).mpr (Or.inl hi)) hz)
    revert hall
    induction n.gaps with
    | nil => intro hall; simp [pieceMeasure]
    | cons p ps ih =>
      intro hall
      apply ae_add_measure_iff.mpr
      exact ⟨hall p (by simp),ih (fun q hq => hall q (List.mem_cons_of_mem p hq))⟩
  · have hall : ∀ B ∈ n.bands, ∀ᵐ z ∂Banded.bandMeasure n.physicalPhase B, z ∈ K := by
      intro B hB
      obtain ⟨iv,hi,rfl⟩ := List.mem_map.mp hB
      exact (realDensityMeasure_carrier _ _ _).mono (fun z hz =>
        hK iv ((numbersInterval_mem n).mpr (Or.inr hi)) hz)
    revert hall
    induction n.bands with
    | nil => intro hall; simp [Banded.bandsMeasure]
    | cons B bs ih =>
      intro hall
      apply ae_add_measure_iff.mpr
      exact ⟨hall B (by simp),ih (fun C hC => hall C (List.mem_cons_of_mem B hC))⟩
 theorem numbersIntervalSystem_total_carrier {D : ClassDRationalDesign} (n : Numbers D)
    (L h hh hstart hfinish hrange harc)
    (heq : ∀ i, (L i).range = Complex.ofReal '' Icc i.val.1 i.val.2) :
    ∀ᵐ z ∂numbersRealTotal n, z ∈ (numbersIntervalSystem n L h hh hstart hfinish hrange harc).supp := by
  apply numbersRealTotal_carrier n
  intro iv hi z hz
  exact Or.inl (mem_iUnion.mpr ⟨⟨iv,hi⟩,by change z∈(L ⟨iv,hi⟩).range; rw [heq]; exact hz⟩)
 theorem numbersIntervalSystem_nodes_carrier {D : ClassDRationalDesign} (n : Numbers D)
    (L h hh hstart hfinish hrange harc)
    (heq : ∀ i, (L i).range = Complex.ofReal '' Icc i.val.1 i.val.2) :
    ∀ᵐ z ∂D.nodeMeasure, z ∈ (numbersIntervalSystem n L h hh hstart hfinish hrange harc).supp :=
  (numbersNodes_le n).absolutelyContinuous.ae_le
    (numbersIntervalSystem_total_carrier n L h hh hstart hfinish hrange harc heq)
 theorem numbersIntervalSystem_charge_carrier {D : ClassDRationalDesign} (n : Numbers D)
    (L h hh hstart hfinish hrange harc)
    (heq : ∀ i, (L i).range = Complex.ofReal '' Icc i.val.1 i.val.2) :
    ∀ᵐ z ∂numbersRealCharge n, z ∈ (numbersIntervalSystem n L h hh hstart hfinish hrange harc).supp :=
  numbersRealCharge_carrier n
    (numbersIntervalSystem_total_carrier n L h hh hstart hfinish hrange harc heq)
#print axioms numbersRealTotal_carrier
#print axioms numbersIntervalSystem_nodes_carrier
end CatalanCore.Uniform.Decay.Machine.LownerSheet

