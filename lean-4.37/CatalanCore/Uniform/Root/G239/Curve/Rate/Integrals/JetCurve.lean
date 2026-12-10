module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.RealizedCurve
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem jet_curve_remainder {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (g : ℝ → ℂ)
    (hcoord : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 →
      (s:ℂ)=1/2+(z+z⁻¹)/4 → f η z=g s) :
    ∃ P₀ : Polynomial GaussianInt, ∃ P : Fin n → Polynomial GaussianInt,
      Encodes width p.centre P₀ ∧ (∀ i, Encodes width (hp.firstPoly i) (P i)) ∧
      ∀ s∈Icc (0:ℝ) 1,
        ‖g s-representedCurve bases p.centre P₀ s-
          affineLinear (fun i => representedCurve bases (hp.firstPoly i) (P i) s) η‖≤
            (p.bounds.remainder:ℝ)/(scale:ℝ) := by
  classical
  obtain ⟨P₀,hP₀,hF₀⟩ := hp.centre_enc
  choose P hP hF using hp.first_enc
  refine ⟨P₀,P,hP₀,hP,?_⟩
  intro s hs
  obtain ⟨z,hz,he⟩ := unitCircle_representation (a:=(0:ℝ)) (h:=(1:ℝ))
    (by norm_num) (by simpa using hs)
  have he' : (s:ℂ)=1/2+(z+z⁻¹)/4 := by simpa using he
  have hi : ‖z⁻¹‖=1 := by simp [norm_inv,hz]
  have hei : (s:ℂ)=1/2+(z⁻¹+(z⁻¹)⁻¹)/4 := by simpa only [inv_inv,add_comm] using he'
  have hg := hcoord s hs z hz he'
  have hgi := hcoord s hs z⁻¹ hi hei
  have hc := representedCurve_average hP₀ hF₀ s z hz he'
  have hL (i : Fin n) := representedCurve_average (hP i) (hF i) s z hz he'
  have hl : affineLinear (fun i => representedCurve bases (hp.firstPoly i) (P i) s) η=
      (affineLinear (fun i => hp.firstFunction i z) η+
        affineLinear (fun i => hp.firstFunction i z⁻¹) η)/2 := by
    unfold affineLinear
    simp_rw [hL]
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  exact average_error_bound (f:=f η) (c:=hp.centreFunction)
    (l:=fun z => affineLinear (fun i => hp.firstFunction i z) η) z hg hgi hc hl
    (hp.remainder_bound η hη z hz) (hp.remainder_bound η hη z⁻¹ hi)

#print axioms jet_curve_remainder
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

