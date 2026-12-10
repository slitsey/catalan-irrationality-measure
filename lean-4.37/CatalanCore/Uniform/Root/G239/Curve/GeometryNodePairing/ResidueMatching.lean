module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ResidueCoefficients
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Filter Topology Bornology CatalanMeasure.Parametric RateIntegrals

theorem match_zero_residue {T : Type*} {l : Filter T} {P : Parameters} (d : AlgebraicData P)
    (z x y : T → ℂ) (c : ℂ) (hz : Tendsto z l (𝓝 0))
    (hx : Tendsto (fun t => z t*x t) l (𝓝 c)) (hy : Tendsto (fun t => z t*y t) l (𝓝 c))
    (hsimple : (zeroCoefficients d 0) 1+2*(zeroCoefficients d 0) 2*c+
      3*(zeroCoefficients d 0) 3*c^2+4*(zeroCoefficients d 0) 4*c^3≠0)
    (hqx : ∀ᶠ t in l, d.G (x t) (z t)=0) (hqy : ∀ᶠ t in l, d.G (y t) (z t)=0)
    (hn : ∀ᶠ t in l, z t≠0) : x=ᶠ[l] y := by
  have he := eventually_eq_of_simple_quartic_limit
    (fun t => zeroCoefficients d (z t)) (zeroCoefficients d 0)
    (fun t => z t*x t) (fun t => z t*y t) c
    (fun j => (zeroCoefficients_continuous d j).continuousAt.tendsto.comp hz) hx hy hsimple
    (by filter_upwards [hqx] with t ht; rw [zeroCoefficients_rescaling,ht,mul_zero])
    (by filter_upwards [hqy] with t ht; rw [zeroCoefficients_rescaling,ht,mul_zero])
  filter_upwards [he,hn] with t ht hnt
  exact mul_left_cancel₀ hnt ht

theorem match_infinity_residue {T : Type*} {l : Filter T} {P : Parameters} (d : AlgebraicData P)
    (z x y : T → ℂ) (c : ℂ) (hz : Tendsto (fun t => (z t)⁻¹) l (𝓝 0))
    (hx : Tendsto (fun t => z t*x t) l (𝓝 c)) (hy : Tendsto (fun t => z t*y t) l (𝓝 c))
    (hsimple : (infinityCoefficients d 0) 1+2*(infinityCoefficients d 0) 2*c+
      3*(infinityCoefficients d 0) 3*c^2+4*(infinityCoefficients d 0) 4*c^3≠0)
    (hqx : ∀ᶠ t in l, d.G (x t) (z t)=0) (hqy : ∀ᶠ t in l, d.G (y t) (z t)=0)
    (hn : ∀ᶠ t in l, z t≠0) : x=ᶠ[l] y := by
  have hroot (v : T → ℂ) (hv : ∀ᶠ t in l, d.G (v t) (z t)=0) :
      ∀ᶠ t in l, quarticValue (infinityCoefficients d (z t)⁻¹) (z t*v t)=0 := by
    filter_upwards [hv,hn] with t ht hnt
    rw [infinityCoefficients_eval,Fields.Sheets.Marked.infinity_rescaling d _ _ (inv_ne_zero hnt)]
    have he : z t*v t*(z t)⁻¹=v t := by field_simp <;> ring
    rw [he,inv_inv,ht,mul_zero]
  have he := eventually_eq_of_simple_quartic_limit
    (fun t => infinityCoefficients d (z t)⁻¹) (infinityCoefficients d 0)
    (fun t => z t*x t) (fun t => z t*y t) c
    (fun j => (infinityCoefficients_continuous d j).continuousAt.tendsto.comp hz) hx hy hsimple
    (hroot x hqx) (hroot y hqy)
  filter_upwards [he,hn] with t ht hnt
  exact mul_left_cancel₀ hnt ht

theorem infinityPath_tendsto_open_infty (a : ℝ) {h : ℝ} (hh : 0<h) {p : ℕ} (hp : 0<p) :
    Tendsto (infinityPath a h p) (𝓝[>] 0)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0<z.im}) := by
  have ht := infinityPath_tendsto_infty a hh hp
  refine tendsto_inf.mpr ⟨(tendsto_inf.mp ht).1,tendsto_principal.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hs
  exact infinityPath_upper a hh p hs

theorem infinityPath_tendsto_open_end (a : ℝ) {h : ℝ} (hh : 0<h) {p : ℕ} (hp : 0<p) :
    Tendsto (infinityPath a h p) (𝓝[<] 1) (𝓝[{z : ℂ | 0<z.im}] (a:ℂ)) := by
  have ht := infinityPath_tendsto_end a hh hp
  refine tendsto_inf.mpr ⟨(tendsto_inf.mp ht).1,tendsto_principal.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with s hs
  exact infinityPath_upper a hh p hs

theorem infinityPath_continuousOn (a h : ℝ) (p : ℕ) :
    ContinuousOn (infinityPath a h p) (Ioo (0:ℝ) 1) := by
  intro s hs
  exact (infinityPath_hasDerivAt a h p (ne_of_gt hs.1)).continuousAt.continuousWithinAt
#print axioms match_zero_residue
#print axioms match_infinity_residue
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
