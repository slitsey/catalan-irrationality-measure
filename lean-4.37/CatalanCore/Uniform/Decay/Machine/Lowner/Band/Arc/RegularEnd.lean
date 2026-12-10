module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.RegularPair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)
 theorem exists_regular_end (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w=Θ w*zPrime d.η w)
    (hp : CoverAux.eval d.P (d.realProjection F.point:ℂ) ≠ 0)
    (h1 : d.realProjection F.point ≠ 1) (he : d.realProjection F.point ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection F.point ≠ r)
    (hphase : (Band.boundaryTrace Θ F.point).re<0) :
    ∃ G : Arc.FiniteEnd A, G.bound=F.bound ∧ G.point=(F.point:ℂ) ∧
      (zPrime d.η G.point*((deriv G.extension G.point)⁻¹*I)).im<0 := by
  obtain ⟨θ,v,hθ,hv,heθ,hev⟩ := Band.regular_boundary_extension d h hΘ hW hexp hder
    F.point_ne_zero hp h1 he hr
  have hθj : Band.boundaryTrace Θ F.point=θ (F.point:ℂ) :=
    (Band.boundaryTrace_eq_analytic_germ hθ heθ).eq_of_nhds
  have hneg : (θ (F.point:ℂ)).re<0 := by rwa [←hθj]
  have hθn : θ (F.point:ℂ) ≠ 0 := by intro hh; rw [hh,Complex.zero_re] at hneg; exact lt_irrefl _ hneg
  have hZ : zPrime d.η (F.point:ℂ) ≠ 0 := by
    have hz : zPrime d.η (F.point:ℂ)=((d.η/2*(1+F.point⁻¹^2):ℝ):ℂ) := by simp [zPrime]
    rw [hz]
    apply Complex.ofReal_ne_zero.mpr
    have hη := h.η_pos
    positivity
  have hd := Band.boundary_derivative hv hθ F.point_ne_zero hev heθ hder
  have hvn : deriv v (F.point:ℂ) ≠ 0 := by rw [hd]; exact mul_ne_zero hθn hZ
  let G : Arc.FiniteEnd A := {
    bound := F.bound
    positive := F.positive
    duration := F.duration
    point := (F.point:ℂ)
    limit := F.limit
    extension := v
    analytic := hv
    noncritical := hvn
    agrees := hev }
  refine ⟨G,rfl,rfl,?_⟩
  change (zPrime d.η (F.point:ℂ)*((deriv v (F.point:ℂ))⁻¹*I)).im<0
  rw [hd]
  have heq : zPrime d.η (F.point:ℂ)*((θ (F.point:ℂ)*zPrime d.η (F.point:ℂ))⁻¹*I)=I/θ (F.point:ℂ) := by
    field_simp [hθn,hZ]
    <;> ring
  rw [heq]
  simp only [Complex.div_im,Complex.I_im,Complex.I_re,one_mul,zero_mul,zero_div,sub_zero]
  exact div_neg_of_neg_of_pos hneg (Complex.normSq_pos.mpr hθn)
end FiniteEnd
#print axioms FiniteEnd.exists_regular_end
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
