module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Defs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAux
open Complex Set CoverAux Integrals
open scoped ComplexConjugate

 theorem liftedRadical_real (ξ η q : ℝ) (hη : 0<η) :
    liftedRadical ξ η (q : ℂ)=(Primitive.R ξ η q : ℂ) := by
  let z : ℂ := (q : ℂ)-upperTip ξ η
  have hzi : z.im= -η := by simp [z,upperTip]
  have hz : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hzi]; linarith))
  have he : (q : ℂ)-lowerTip ξ η=conj z := by simp [z,upperTip,lowerTip,sub_eq_add_neg]
  have hs : Complex.sqrt (conj z)=conj (Complex.sqrt z) := by
    change (conj z)^(2⁻¹ : ℂ)=conj (z^(2⁻¹ : ℂ))
    simpa only [map_inv₀,map_ofNat] using Complex.conj_cpow z (2⁻¹ : ℂ) (Complex.slitPlane_arg_ne_pi hz)
  have hp : liftedRadical ξ η (q : ℂ)=((Complex.normSq (Complex.sqrt z) : ℝ) : ℂ) := by
    rw [liftedRadical,he,hs]
    exact Complex.mul_conj (Complex.sqrt z)
  rw [hp]
  congr 1
  have hsq := liftedRadical_sq ξ η (q : ℂ)
  rw [hp] at hsq
  have hsreal : Complex.normSq (Complex.sqrt z)^2=(q-ξ)^2+η^2 := by exact_mod_cast hsq
  have hR := Primitive.R_square ξ η q
  have hRp := Primitive.R_positive ξ η q hη
  have hp0 := Complex.normSq_nonneg (Complex.sqrt z)
  nlinarith

 theorem coverLift_real (ξ η q : ℝ) (hη : 0<η) :
    coverLift ξ η (q : ℂ)=(Primitive.w ξ η q : ℂ) := by
  simp only [coverLift,liftedRadical_real ξ η q hη,Primitive.w,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_sub]

 theorem finiteEndpoint_real (g : FiniteFactors) (hη : 0<g.η) :
    g.liftedEndpoint=Primitive.w g.ξ g.η g.q := by
  rw [FiniteFactors.liftedEndpoint,coverLift_real g.ξ g.η g.q hη,Complex.ofReal_re]

#print axioms finiteEndpoint_real
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAux
