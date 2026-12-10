module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityBoundary
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Bornology

theorem infinity_residues_antitone (r : Fin 4 → ℂ → ℂ) (c : Fin 4 → ℂ) (b : ℝ)
    (hc : ∀ i, Tendsto (fun z : ℂ => z*r i z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (c i)))
    (hg : ∀ i x, x < b → HasUpperGerm (r i) x)
    (hs : ∀ x < b, StrictMono (fun i => (boundaryValue (r i) x).re)) :
    Antitone (fun i => (c i).re) := by
  have ht : Tendsto (fun x : ℝ => x) atBot (cobounded ℝ ⊓ 𝓟 (Set.Iio b)) := by
    apply tendsto_inf.mpr
    exact ⟨tendsto_id.mono_right IsOrderBornology.atBot_le_cobounded,
      tendsto_principal.mpr (eventually_lt_atBot b)⟩
  have hl (i : Fin 4) : Tendsto (fun x : ℝ => x*(boundaryValue (r i) x).re) atBot (𝓝 (c i).re) := by
    have hb := (boundary_profile_cobounded (hc i) (fun x hx => hg i x hx)
      (fun _ _ => continuousAt_id)).comp ht
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hb
    simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hh
  intro i j hij
  apply le_of_tendsto_of_tendsto (hl j) (hl i)
  filter_upwards [eventually_lt_atBot b,eventually_le_atBot (0 : ℝ)] with x hxb hx0
  exact mul_le_mul_of_nonpos_left ((hs x hxb).monotone hij) hx0

#print axioms infinity_residues_antitone
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
