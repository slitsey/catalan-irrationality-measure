module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.DoubleFiber
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ExtremalPair
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial

theorem ordered_limits_real {α : Type*} {l : Filter α} [NeBot l]
    (r : Fin 4 → α → ℂ) (v : Fin 4 → ℂ)
    (hv : ∀ i, Tendsto (r i) l (𝓝 (v i)))
    (hr : ∀ᶠ t in l, ∀ i, (r i t).im=0)
    (ho : ∀ᶠ t in l, StrictMono (fun i => (r i t).re)) :
    (∀ i, (v i).im=0) ∧ Monotone (fun i => (v i).re) := by
  constructor
  · intro i
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hv i))
      (tendsto_const_nhds.congr' (hr.mono (fun t ht => (ht i).symm)))
  · intro i j hij
    apply le_of_tendsto_of_tendsto
      (Complex.continuous_re.continuousAt.tendsto.comp (hv i))
      (Complex.continuous_re.continuousAt.tendsto.comp (hv j))
    exact ho.mono (fun t ht => ht.monotone hij)

theorem minimum_ordered_double_limits {p : ℂ[X]} {L : ℂ} (hL : L ≠ 0)
    (v : Fin 4 → ℂ) (hfactor : p=C L*∏ i : Fin 4, (X-C (v i)))
    (hreal : ∀ i, (v i).im=0) (hmono : Monotone (fun i => (v i).re))
    (y : ℝ) (hy : ∀ i, y ≤ (v i).re)
    (hc : p.IsRoot (y : ℂ)) (hd : p.derivative.IsRoot (y : ℂ))
    (hdd : p.derivative.derivative.eval (y : ℂ) ≠ 0) :
    ∀ i, v i=(y : ℂ) ↔ i=0 ∨ i=1 := by
  classical
  have he (i : Fin 4) : (v i).re=y ↔ v i=(y : ℂ) := by
    constructor
    · intro hi; apply Complex.ext <;> simp only [hi,hreal,Complex.ofReal_re,Complex.ofReal_im]
    · intro hi; rw [hi,Complex.ofReal_re]
  have hcard : ((Finset.univ : Finset (Fin 4)).filter (fun i => (v i).re=y)).card=2 := by
    simp_rw [he]
    exact double_root_fiber_card hL v hfactor hc hd hdd
  intro i
  rw [← he i]
  exact minimum_double_fiber (fun i => (v i).re) hmono y hy hcard i

#print axioms ordered_limits_real
#print axioms minimum_ordered_double_limits
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
