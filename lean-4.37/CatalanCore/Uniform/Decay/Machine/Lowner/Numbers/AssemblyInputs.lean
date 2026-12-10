module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Signs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

/-- Literal finite-boundary arguments for band_sphere_ends, for either marked
endpoint. The only temporary inputs are the C21 infinity limits. -/
theorem old_band_inputs_of_limits (hb : n.oldBand=true)
    (hleft : Tendsto n.toNumbersAlgebra.U atBot (𝓝 (-n.L)))
    (hright : Tendsto n.toNumbersAlgebra.U atTop (𝓝 n.L)) :
    n.old ∈ n.toNumbersAlgebra.certificate.bands ∧
    (∀ x ∈ Icc n.old.1 n.old.2, rawTrace n.data n.toNumbersAlgebra.potential x=0) ∧
    (∀ x < n.old.1, rawTrace n.data n.toNumbersAlgebra.potential x<0) ∧
    (∀ x > n.old.2, 0<rawTrace n.data n.toNumbersAlgebra.potential x) ∧
    (n.old.1+n.old.2)/2 ∈ Ioo n.old.1 n.old.2 ∧
    (n.J-n.old.1)*(n.J-n.old.2)=0 ∧
    (rawPhase n.data n.toNumbersAlgebra.phase ((n.old.1+n.old.2)/2)).im *
      (2*n.J-n.old.1-n.old.2)>0 := by
  have hm : n.old ∈ n.toNumbersAlgebra.certificate.bands := by
    change n.old ∈ n.intervals
    rw [n.interval_layout]
    simp [hb]
  have hs := n.real_signs_of_limits hleft hright
  refine ⟨hm,hs.2.1,hs.1,hs.2.2,?_,n.J_end,n.marking hb⟩
  constructor <;> linarith [n.old_simple hb]

 theorem band_H_endpoints {iv : ℝ × ℝ} (hi : iv ∈ n.toNumbersAlgebra.certificate.bands) :
    CoverAux.eval n.data.H (iv.1 : ℂ) ≠ 0 ∧ CoverAux.eval n.data.H (iv.2 : ℂ) ≠ 0 := by
  constructor
  · rw [eval_real]; exact_mod_cast (n.H_endpoints iv hi).1
  · rw [eval_real]; exact_mod_cast (n.H_endpoints iv hi).2

#print axioms old_band_inputs_of_limits
#print axioms band_H_endpoints
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
