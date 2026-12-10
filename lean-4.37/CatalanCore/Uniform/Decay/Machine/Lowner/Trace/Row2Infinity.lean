module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2CoverDerivative
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Infinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Complex Filter Topology

noncomputable def scaledZ (v : Numbers.Values) (ζ : ℂ) : ℂ :=
  (v.xi:ℂ)*ζ + (v.eta:ℂ)/2*(ζ^2-1)
noncomputable def scaledY (v : Numbers.Values) (ζ : ℂ) : ℂ :=
  (Real.sqrt v.A:ℂ)*(scaledZ v ζ-(v.s:ℂ)*ζ)*(-(v.eta:ℂ)/2*(1+ζ^2))*ζ^2
noncomputable def scaledN (v : Numbers.Values) (ζ : ℂ) : ℂ :=
  -(scaledZ v ζ)^4 + ((Numbers.k:ℝ):ℂ)*ζ*(scaledZ v ζ)^3 +
    ((Numbers.b:ℝ):ℂ)*ζ^2*(scaledZ v ζ)^2 + ((Numbers.d:ℝ):ℂ)*ζ^3*scaledZ v ζ+(v.v:ℂ)*ζ^4
noncomputable def scaledE (v : Numbers.Values) (ζ : ℂ) : ℂ :=
  (scaledZ v ζ)^4*(scaledZ v ζ+((Numbers.g:ℝ):ℂ)*ζ)^2*
    (scaledZ v ζ-ζ)*(scaledZ v ζ-((Numbers.e:ℝ):ℂ)*ζ)
noncomputable def normInfinity (v : Numbers.Values) (ζ : ℂ) : ℝ :=
  ‖scaledN v ζ+scaledY v ζ‖^2/‖scaledE v ζ‖

 theorem scaledZ_eq (v : Numbers.Values) {ζ : ℂ} (hζ : ζ ≠ 0) :
    scaledZ v ζ = ζ*(coverData v).z (CoverAux.deck ζ) := by
  simp only [scaledZ,CoverAux.Data.z,coverData,CoverAux.projection,CoverAux.deck]
  push_cast
  field_simp [hζ]
  <;> ring

 theorem normInfinity_eq (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    {ζ : ℂ} (hζ : ζ ∈ CoverAux.upper) :
    normInfinity v ζ = ‖(coverData v).phaseExp (CoverAux.deck ζ)‖^2 := by
  let d := coverData v
  let w := CoverAux.deck ζ
  let z := d.z w
  have hζ0 := CoverAux.upper_ne_zero hζ
  have hZ : scaledZ v ζ = ζ*z := scaledZ_eq v hζ0
  have hT : -(v.eta:ℂ)/2*(1+ζ^2) = ζ*CoverAux.tipRoot v.eta w := by
    dsimp [w,CoverAux.deck,CoverAux.tipRoot]
    push_cast
    field_simp [hζ0]
    <;> ring
  have hN : scaledN v ζ = ζ^4*CoverAux.eval d.N z := by
    simp only [scaledN,hZ,d,coverData,CoverAux.eval,Numbers.numerator]
    simp
    ring
  have hY : scaledY v ζ = ζ^4*d.y w := by
    rw [scaledY,hZ,hT,y_formula]
    change _ = ζ^4*((Real.sqrt v.A:ℂ)*(z-(v.s:ℂ))*CoverAux.tipRoot v.eta w)
    ring
  have hE : scaledE v ζ = ζ^8*CoverAux.eval d.E z := by
    rw [scaledE,hZ,coverData_E]
    simp [CoverAux.eval,Numbers.energy]
    ring
  unfold normInfinity
  rw [hN,hY,←mul_add,hE,←d.piValue_sq w]
  change ‖ζ^4*(CoverAux.eval d.N z+d.y w)‖^2/‖ζ^8*d.piValue w^2‖ = _
  simp only [CoverAux.Data.phaseExp,norm_mul,norm_pow,norm_div]
  have hp := norm_ne_zero_iff.mpr (d.piValue_ne_zero hn.eta_pos (CoverAux.deck_mem_upper hζ))
  have hz := norm_ne_zero_iff.mpr hζ0
  field_simp
  <;> ring

 theorem normInfinity_zero (v : Numbers.Values) (hη : 0 < v.eta) : normInfinity v 0 = 1 := by
  simp [normInfinity,scaledN,scaledY,scaledE,scaledZ,norm_pow,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hη,div_pow]
  field_simp [hη.ne']
  <;> ring

 theorem normInfinity_continuousAt (v : Numbers.Values) (hη : 0 < v.eta) :
    ContinuousAt (normInfinity v) 0 := by
  apply ContinuousAt.div
  · unfold scaledN scaledY scaledZ
    fun_prop
  · unfold scaledE scaledZ
    fun_prop
  · simp [scaledE,scaledZ,hη.ne']

 theorem phaseExp_norm_limit (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v) :
    Tendsto (fun ζ => ‖(coverData v).phaseExp (CoverAux.deck ζ)‖^2)
      (𝓝[CoverAux.upper] 0) (𝓝 1) := by
  have h := (normInfinity_continuousAt v hn.eta_pos).tendsto
  rw [normInfinity_zero v hn.eta_pos] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with ζ hζ; exact normInfinity_eq v hn hζ)

#print axioms phaseExp_norm_limit
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

