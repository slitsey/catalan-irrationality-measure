module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.AlgebraicSign
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
open Set Filter Topology Complex
open Band CoverAux
open CatalanCore.Uniform.Decay.Class

noncomputable def radicalProduct (d : Data) (x : ℝ) : ℝ :=
  d.N.eval x*(d.yExtension x (rawLift d x : ℂ)).re

 theorem phase_sign_algebra {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    {x : ℝ} (hx : x∉realTracePoints n.data) (hout : ∀ iv∈n.intervals,x∉Icc iv.1 iv.2) :
    (0<radicalProduct n.data x → 0<(rawPhase n.data n.phase x).re) ∧
    (radicalProduct n.data x<0 → (rawPhase n.data n.phase x).re<0) := by
  obtain ⟨hp,h1,he,hH,hr,hN⟩ := realTracePoints_regular n.data n.admissible hx
  have hΔ : 0<n.data.N.eval x^2-n.data.E.eval x := by
    have hne : n.data.N.eval x^2-n.data.E.eval x≠0 := by
      intro hz
      rcases zero_discriminant_named n.data n.admissible hz with hh|hh
      · exact hH hh
      · exact hr x hh rfl
    by_contra hh
    have hneg := lt_of_le_of_ne (le_of_not_gt hh) hne
    obtain ⟨iv,hi,hxi⟩ := (n.certificate.negative_iff n.admissible x).mp hneg
    exact hout iv hi (Ioo_subset_Icc_self hxi)
  have hj := ne_of_gt (rawLift_pos n.data n.admissible.η_pos x)
  have hproj := rawLift_projection n.data n.admissible.η_pos x
  have hs := boundary_squares n.data n.admissible hj
  rw [hproj] at hs
  obtain ⟨hyi,hyr⟩ := real_radical hs.2 hΔ
  have hy : n.data.yExtension x (rawLift n.data x : ℂ)=((n.data.yExtension x (rawLift n.data x : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [hyi]
  have hsq : n.data.N.eval x^2-(n.data.yExtension x (rawLift n.data x : ℂ)).re^2=n.data.E.eval x := by
    have hh := congrArg Complex.re hs.2
    simp only [pow_two,mul_re,hyi,mul_zero,sub_zero,ofReal_re] at hh
    nlinarith
  have hex := phaseTrace_exponential n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1
    (j := rawLift n.data x) ⟨hj,by simpa only [hproj] using hp,by simpa only [hproj] using h1,by simpa only [hproj] using he⟩
  rw [hproj] at hex
  change Complex.exp (rawPhase n.data n.phase x)=
    (CoverAux.eval n.data.N (n.data.z (rawLift n.data x : ℂ))+n.data.yExtension x (rawLift n.data x : ℂ))/
      n.data.piExtension x (n.data.z (rawLift n.data x : ℂ)) at hex
  rw [Data.z_ofReal,hproj,eval_real,hy,←ofReal_add] at hex
  exact ⟨fun h => phase_real_pos_of_real_radical (regular_E_ne_zero n.data hp h1 he) hs.1 hsq hex h,
    fun h => phase_real_neg_of_real_radical (regular_E_ne_zero n.data hp h1 he) hs.1 hsq hex h⟩
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.phase_sign_algebra
