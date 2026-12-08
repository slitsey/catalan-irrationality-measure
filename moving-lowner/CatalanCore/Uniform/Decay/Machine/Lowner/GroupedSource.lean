module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupedResidues
public import CatalanCore.Uniform.Decay.Machine.Lowner.FiniteSourceActive
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Uniform.Decay.Class

instance groupedResidueMeasurableSpace (D : ClassDRationalDesign) :
    MeasurableSpace (GroupedResidueLabel D) := ⊤

instance groupedResidueMeasurableSingleton (D : ClassDRationalDesign) :
    MeasurableSingletonClass (GroupedResidueLabel D) := ⟨fun _ => by trivial⟩

abbrev GroupedArcLabel (D : ClassDRationalDesign) := FiniteSourceLabel (GroupedResidueLabel D)

noncomputable def groupedSourceMeasure (D : ClassDRationalDesign) (P : ClassDPhysicalPaths D)
    (r : ℕ) : Measure (GroupedArcLabel D) := FiniteSource.measure (groupedResidueLabels D r P.crossing)

instance groupedSource_sigmaFinite (D : ClassDRationalDesign) (P : ClassDPhysicalPaths D) (r : ℕ) :
    SigmaFinite (groupedSourceMeasure D P r) := by unfold groupedSourceMeasure; infer_instance

def groupedArcActive (D : ClassDRationalDesign) (x : ℝ) (n r : ℕ) : GroupedArcLabel D → Prop :=
  FiniteSource.active (groupedResidueLabels D r ((n : ℝ)*x))

theorem groupedSource_ae_active (D : ClassDRationalDesign) (P : ClassDPhysicalPaths D) (x : ℝ)
    (n r k : ℕ) (hP : P.crossing=(n : ℝ)*x) :
    ∀ᵐ q : Fin k → GroupedArcLabel D ∂Measure.pi (fun _ => groupedSourceMeasure D P r),
      ∀ i,groupedArcActive D x n r (q i) := by
  simpa only [groupedArcActive,groupedSourceMeasure,hP] using
    FiniteSource.ae_active_pi (groupedResidueLabels D r P.crossing) k

#print axioms groupedSource_ae_active
end CatalanCore.Uniform.Decay.Machine.Lowner
