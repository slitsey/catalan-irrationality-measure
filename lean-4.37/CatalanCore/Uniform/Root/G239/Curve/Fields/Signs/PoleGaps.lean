module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.ResidueSeed
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Intervals
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Propagation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_pole_gap_seeds {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    (∃ x ∈ Ioo 0 e.s₁, (y 3 x).re < (y 2 x).re) ∧
    (∃ x ∈ e.interval 5, (y 2 x).re < (y 3 x).re) ∧
    (∃ x ∈ e.interval 6, (y 2 x).re < (y 0 x).re) := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hn : 0 < (P.n0 : ℝ) := by exact_mod_cast h.admissible.1
  have hb : 0 < (P.b0 : ℝ) := by exact_mod_cast h.admissible.2.1
  have hq : 0 < (P.q0 : ℝ) := by exact_mod_cast h.admissible.2.2.1
  have hh : 0 < (P.h0 : ℝ) := by exact_mod_cast h.admissible.2.2.2.1
  have hzero : Tendsto (fun z : ℂ => (z-(0 : ℝ))*(y 2 z-y 3 z))
      (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ)) (𝓝 ((P.b0/P.n0 : ℝ) : ℂ)) := by
    simpa [mul_sub,AlgebraicData.b1] using (hy.mark_zero 2).sub (hy.mark_zero 3)
  have hone : Tendsto (fun z : ℂ => (z-(1 : ℝ))*(y 2 z-y 3 z))
      (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 ((P.q0/P.n0 : ℝ) : ℂ)) := by
    simpa [mul_sub,AlgebraicData.b2] using (hy.mark_one 2).sub (hy.mark_one 3)
  have htop : Tendsto (fun z : ℂ => (z-(1 : ℝ))*(y 0 z-y 2 z))
      (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 ((P.h0/P.n0 : ℝ) : ℂ)) := by
    simpa [mul_sub] using (hy.mark_one 0).sub (hy.mark_one 2)
  have hcl0 : (0 : ℝ) ∈ closure (Ioo 0 e.s₁) := by
    rw [closure_Ioo hs0.ne]; exact ⟨le_rfl,hs0.le⟩
  have hcl1 : (1 : ℝ) ∈ closure (Ioo e.s₂ 1) := by
    rw [closure_Ioo hs1.ne]; exact ⟨hs1.le,le_rfl⟩
  have hcltop : (1 : ℝ) ∈ closure (Ioo 1 e.m₁) := by
    rw [closure_Ioo hm1.ne]; exact ⟨le_rfl,hm1.le⟩
  obtain ⟨x,hx,hpos⟩ := hy.residue_gap_seed 3 (J := Ioo 0 e.s₁)
    (fun x hx => show x ∈ e.interval 3 from ⟨by linarith [hx.1],hx.2⟩)
    (fun x hx => ne_of_gt hx.1) 2 3 (div_pos hb hn) hcl0 hzero
  have hleft : ∃ x ∈ Ioo 0 e.s₁, (y 3 x).re < (y 2 x).re := by
    refine ⟨x,hx,?_⟩
    have hp := (mul_pos_iff.mp hpos).resolve_right (fun ht => (not_lt_of_ge hx.1.le) (by simpa using ht.1))
    exact sub_pos.mp hp.2
  obtain ⟨x,hx,hpos⟩ := hy.residue_gap_seed 5 (J := Ioo e.s₂ 1)
    (fun x hx => show x ∈ e.interval 5 from hx)
    (fun x hx => ne_of_gt (by linarith [hx.1] : 0 < x)) 2 3 (div_pos hq hn) hcl1 hone
  have hright : ∃ x ∈ e.interval 5, (y 2 x).re < (y 3 x).re := by
    refine ⟨x,hx,?_⟩
    rcases mul_pos_iff.mp hpos with ht | ht
    · linarith [hx.2,ht.1]
    · exact sub_neg.mp ht.2
  obtain ⟨x,hx,hpos⟩ := hy.residue_gap_seed 6 (J := Ioo 1 e.m₁)
    (fun x hx => show x ∈ e.interval 6 from hx)
    (fun x hx => ne_of_gt (by linarith [hx.1] : 0 < x)) 0 2 (div_pos hh hn) hcltop htop
  refine ⟨hleft,hright,x,hx,?_⟩
  rcases mul_pos_iff.mp hpos with ht | ht
  · exact sub_pos.mp ht.2
  · linarith [hx.1,ht.1]

#print axioms quartic_pole_gap_seeds
end CatalanCore.Uniform.Root.G239.Curve
