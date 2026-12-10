module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Extension
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.ClosedInfinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem exists_real_continuous_primitives {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) (he : EndFields P e y) :
    ∃ g : Fin 4 → ℂ → ℂ, ∃ l : Fin 4 → ℝ,
      (∀ k, ContinuousOn (g k) {z : ℂ | 0 ≤ z.im}) ∧
      (∀ k z, 0 < z.im → HasDerivAt (g k) (correctedSheet P y k z) z) ∧
      ∀ k, Tendsto (fun z => g k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (l k : ℂ)) := by
  obtain ⟨g,hc,hd⟩ := exists_continuous_corrected_primitives hy he
  choose L hL using fun k => hy.continuous_primitive_infty h k (hc k) (hd k)
  let g' : Fin 4 → ℂ → ℂ := fun k z => g k z-((L k).im : ℂ)*I
  let l' : Fin 4 → ℝ := fun k => (L k).re
  refine ⟨g',l',?_,?_,?_⟩
  · intro k
    exact (hc k).sub continuousOn_const
  · intro k z hz
    exact (hd k z hz).sub_const (((L k).im : ℂ)*I)
  · intro k
    have hval : L k-((L k).im : ℂ)*I=((L k).re : ℂ) := by
      apply Complex.ext <;> simp
    have ht := (hL k).sub_const (((L k).im : ℂ)*I)
    rw [hval] at ht
    have hf : (fun z => g' k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)=
        (fun z => (g k z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)-((L k).im : ℂ)*I) := by
      funext z; dsimp [g']; ring
    rw [hf]
    exact ht

#print axioms exists_real_continuous_primitives
end CatalanCore.Uniform.Root.G239.Curve
