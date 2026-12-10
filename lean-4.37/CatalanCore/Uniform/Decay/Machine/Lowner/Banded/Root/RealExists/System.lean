module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists.Measures
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open Set Complex Filter Topology MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open LownerSheet
 theorem intervalLeg_start {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    (intervalLeg n iv).γ 0=(iv.val.1:ℂ) := by
  rw [intervalLeg_gamma]
  exact realSmoothLeg_start _ _ (intervalLeg_strict n iv)
 theorem intervalLeg_finish {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    (intervalLeg n iv).γ 1=(iv.val.2:ℂ) := by
  rw [intervalLeg_gamma]
  exact realSmoothLeg_finish _ _ (intervalLeg_strict n iv)
 theorem intervalLeg_range_real {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) {z : ℂ}
    (hz : z∈(intervalLeg n iv).range) : z.im=0 ∧ z.re∈Icc iv.val.1 iv.val.2 := by
  rw [intervalLeg_range] at hz
  obtain ⟨r,hr,rfl⟩ := hz
  exact ⟨ofReal_im _,hr⟩
noncomputable def realSystem {D : ClassDRationalDesign} (n : Numbers D) : LegSystem (numbersIntervalSet n) :=
  numbersIntervalSystem n (intervalLeg n) (intervalDensity n) (intervalDensity_hol n)
    (intervalLeg_start n) (intervalLeg_finish n) (fun i z hz => intervalLeg_range_real n i hz)
    (fun i z hz => intervalLeg_arc n i hz)
 theorem realSystem_interval_subset {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    Complex.ofReal '' Icc iv.val.1 iv.val.2⊆(realSystem n).supp := by
  intro z hz
  exact Or.inl (mem_iUnion.mpr ⟨iv,by change z∈(intervalLeg n iv).range; rw [intervalLeg_range]; exact hz⟩)
 theorem realSystem_total_carrier {D : ClassDRationalDesign} (n : Numbers D) :
    ∀ᵐ z ∂numbersRealTotal n,z∈(realSystem n).supp := by
  apply numbersIntervalSystem_total_carrier
  exact intervalLeg_range n
 theorem realSystem_nodes_carrier {D : ClassDRationalDesign} (n : Numbers D) :
    ∀ᵐ z ∂D.nodeMeasure,z∈(realSystem n).supp :=
  (numbersNodes_le n).absolutelyContinuous.ae_le (realSystem_total_carrier n)
 theorem realSystem_charge_carrier {D : ClassDRationalDesign} (n : Numbers D) :
    ∀ᵐ z ∂numbersRealCharge n,z∈(realSystem n).supp := numbersRealCharge_carrier n (realSystem_total_carrier n)
 theorem realSystem_transform {D : ClassDRationalDesign} (n : Numbers D) {z : ℂ} (hz : z∉(realSystem n).supp) :
    (realSystem n).T z=cauchyTransform (numbersRealCharge n) z-cauchyTransform D.nodeMeasure z := by
  have hti (i : numbersIntervalSet n) : z∉Complex.ofReal '' Icc i.val.1 i.val.2 :=
    fun hh => hz (realSystem_interval_subset n i hh)
  have hTotal (i : numbersIntervalSet n) : Integrable (fun s : ℂ => (z-s)⁻¹) (intervalTotal n i.val) := by
    haveI := intervalTotal_finite n i
    exact cauchy_kernel_integrable (realSystem n).isClosed_supp
      ((intervalTotal_carrier n i).mono (fun s hs => realSystem_interval_subset n i hs)) hz
  have hNodes (i : numbersIntervalSet n) : Integrable (fun s : ℂ => (z-s)⁻¹) (intervalNodes n i) := by
    haveI := intervalNodes_finite n i
    exact cauchy_kernel_integrable (realSystem n).isClosed_supp
      ((intervalNodes_carrier n i).mono (fun s hs => realSystem_interval_subset n i hs)) hz
  obtain ⟨bt,At,ht⟩ := numbersRealTotal_ball n
  haveI := SolvesAux.finite_of_ball ht
  obtain ⟨bn,An,hn⟩ := SolvesAux.nodes_ball D
  haveI := SolvesAux.finite_of_ball hn
  have hiNodes := cauchy_kernel_integrable (realSystem n).isClosed_supp (realSystem_nodes_carrier n) hz
  have he : (realSystem n).T z=cauchyTransform (numbersRealTotal n) z-2*cauchyTransform D.nodeMeasure z := by
    change (∑ i,legTransform (intervalLeg n i) (intervalDensity n i) z)=_
    simp_rw [intervalLeg_transform n _ (hti _)]
    rw [Finset.sum_sub_distrib,←cauchyTransform_fintype_sum _ z hTotal,intervalTotal_sum,
      ←cauchyTransform_fintype_sum _ z hNodes,intervalNodes_sum,
      cauchyTransform_add _ _ _ hiNodes hiNodes]
    ring
  rw [he]
  symm
  exact realRemainder_signed_cauchy (numbersNodes_le n) (realSystem n).isClosed_supp
    (realSystem_total_carrier n) (realSystem_nodes_carrier n) hz
#print axioms realSystem_transform
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
