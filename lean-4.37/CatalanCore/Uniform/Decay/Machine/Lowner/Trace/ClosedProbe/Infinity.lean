module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.CoverDerivative
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Infinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Complex Filter Topology

noncomputable def scaledZ (p : Parameters) (v : Coordinates) (ε : ℝ) (ζ : ℂ) : ℂ :=
  (v.xi:ℂ)*ζ + (v.eta:ℂ)/2*(ζ^2-1)
noncomputable def scaledY (p : Parameters) (v : Coordinates) (ε : ℝ) (ζ : ℂ) : ℂ :=
  (Real.sqrt v.A:ℂ)*(ε:ℂ)*(scaledZ p v ε ζ-(v.s:ℂ)*ζ)*(-(v.eta:ℂ)/2*(1+ζ^2))*ζ^2
noncomputable def scaledN (p : Parameters) (v : Coordinates) (ε : ℝ) (ζ : ℂ) : ℂ :=
  (ε:ℂ)*(-(scaledZ p v ε ζ)^4 + ((p.k:ℝ):ℂ)*ζ*(scaledZ p v ε ζ)^3 +
    ((p.b:ℝ):ℂ)*ζ^2*(scaledZ p v ε ζ)^2 + ((p.d:ℝ):ℂ)*ζ^3*scaledZ p v ε ζ+(v.v:ℂ)*ζ^4)
noncomputable def scaledE (p : Parameters) (v : Coordinates) (ε : ℝ) (ζ : ℂ) : ℂ :=
  (scaledZ p v ε ζ)^4*(scaledZ p v ε ζ+((p.g:ℝ):ℂ)*ζ)^2*
    (scaledZ p v ε ζ-ζ)*(scaledZ p v ε ζ-((p.e:ℝ):ℂ)*ζ)
noncomputable def normInfinity (p : Parameters) (v : Coordinates) (ε : ℝ) (ζ : ℂ) : ℝ :=
  ‖scaledN p v ε ζ+scaledY p v ε ζ‖^2/‖scaledE p v ε ζ‖

 theorem scaledZ_eq (p : Parameters) (v : Coordinates) (ε : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    scaledZ p v ε ζ = ζ*(coverData p v ε).z (CoverAux.deck ζ) := by
  simp only [scaledZ,CoverAux.Data.z,coverData,CoverAux.projection,CoverAux.deck]
  push_cast
  field_simp [hζ]
  <;> ring

 theorem normInfinity_eq (p : Parameters) (v : Coordinates) (ε : ℝ) (hv : Shape p v)
    {ζ : ℂ} (hζ : ζ ∈ CoverAux.upper) :
    normInfinity p v ε ζ = ‖(coverData p v ε).phaseExp (CoverAux.deck ζ)‖^2 := by
  let d := coverData p v ε
  let w := CoverAux.deck ζ
  let z := d.z w
  have hζ0 := CoverAux.upper_ne_zero hζ
  have hZ : scaledZ p v ε ζ = ζ*z := scaledZ_eq p v ε hζ0
  have hT : -(v.eta:ℂ)/2*(1+ζ^2) = ζ*CoverAux.tipRoot v.eta w := by
    dsimp [w,CoverAux.deck,CoverAux.tipRoot]
    push_cast
    field_simp [hζ0]
    <;> ring
  have hN : scaledN p v ε ζ = ζ^4*CoverAux.eval d.N z := by
    simp only [scaledN,hZ,d,coverData,CoverAux.eval,numerator]
    simp
    ring
  have hY : scaledY p v ε ζ = ζ^4*d.y w := by
    rw [scaledY,hZ,hT,y_formula]
    change _ = ζ^4*((Real.sqrt v.A:ℂ)*(ε:ℂ)*(z-(v.s:ℂ))*CoverAux.tipRoot v.eta w)
    ring
  have hE : scaledE p v ε ζ = ζ^8*CoverAux.eval d.E z := by
    rw [scaledE,hZ,coverData_E]
    simp [CoverAux.eval,energy]
    ring
  unfold normInfinity
  rw [hN,hY,←mul_add,hE,←d.piValue_sq w]
  change ‖ζ^4*(CoverAux.eval d.N z+d.y w)‖^2/‖ζ^8*d.piValue w^2‖ = _
  simp only [CoverAux.Data.phaseExp,norm_mul,norm_pow,norm_div]
  have hp := norm_ne_zero_iff.mpr (d.piValue_ne_zero hv.eta_pos (CoverAux.deck_mem_upper hζ))
  have hz := norm_ne_zero_iff.mpr hζ0
  field_simp
  <;> ring

 theorem normInfinity_zero (p : Parameters) (v : Coordinates) (ε : ℝ) (hη : 0 < v.eta) (hε : ε^2=1) : normInfinity p v ε 0 = 1 := by
  simp [normInfinity,scaledN,scaledY,scaledE,scaledZ,norm_pow,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hη,div_pow,mul_pow,sq_abs,hε]
  field_simp [hη.ne']
  <;> ring

 theorem normInfinity_continuousAt (p : Parameters) (v : Coordinates) (ε : ℝ) (hη : 0 < v.eta) :
    ContinuousAt (normInfinity p v ε) 0 := by
  apply ContinuousAt.div
  · unfold scaledN scaledY scaledZ
    fun_prop
  · unfold scaledE scaledZ
    fun_prop
  · simp [scaledE,scaledZ,hη.ne']

 theorem phaseExp_norm_limit (p : Parameters) (v : Coordinates) (ε : ℝ) (hv : Shape p v) (hε : ε^2=1) :
    Tendsto (fun ζ => ‖(coverData p v ε).phaseExp (CoverAux.deck ζ)‖^2)
      (𝓝[CoverAux.upper] 0) (𝓝 1) := by
  have h := (normInfinity_continuousAt p v ε hv.eta_pos).tendsto
  rw [normInfinity_zero p v ε hv.eta_pos hε] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with ζ hζ; exact normInfinity_eq p v ε hv hζ)

#print axioms phaseExp_norm_limit
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe




