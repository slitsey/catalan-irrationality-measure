module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.LocalLimit

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Metric
open CatalanMeasure.Parametric CatalanCore.Uniform.Decay.Machine.RH

 theorem SheetFields.residue_gap_seed {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    (I : Fin 9) {J : Set ℝ} (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0)
    (i j : Fin 4) {c a : ℝ} (ha : 0 < a) (hcl : c ∈ closure J)
    (ht : Tendsto (fun z : ℂ => (z-c)*(y i z-y j z))
      (𝓝[{z : ℂ | 0 < z.im}] (c : ℂ)) (𝓝 (a : ℂ))) :
    ∃ x ∈ J, 0 < (x-c)*((y i x).re-(y j x).re) := by
  let H : ℂ → ℂ := fun z => (z-c)*(y i z-y j z)
  have hc (x : ℝ) (hx : x ∈ J) : ContinuousWithinAt H {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    (continuousWithinAt_id.sub continuousWithinAt_const).mul
      ((hy.upper_continuousWithinAt I (hJI hx) (hJ0 x hx) i).sub
        (hy.upper_continuousWithinAt I (hJI hx) (hJ0 x hx) j))
  obtain ⟨r,hr,hbound⟩ := real_bound_of_upperAt hc ht (half_pos ha)
  obtain ⟨x,hx,hxr⟩ := Metric.mem_closure_iff.mp hcl r hr
  refine ⟨x,hx,?_⟩
  have hb := hbound x hx (by simpa [dist_comm] using hxr)
  have hn := Complex.re_le_norm ((a : ℂ)-H x)
  rw [norm_sub_rev] at hn
  have he : ((a : ℂ)-H x).re = a-(x-c)*((y i x).re-(y j x).re) := by
    simp [H,Complex.mul_re]
    <;> ring
  rw [he] at hn
  linarith

#print axioms SheetFields.residue_gap_seed
end CatalanCore.Uniform.Root.G239.Curve
