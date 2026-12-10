module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.HolomorphicReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def pairAverage (f g : ℂ → ℂ) (z : ℂ) : ℂ := (f z + g z) / 2

def PairPreserved (I : Fin 9) (k l : Fin 4) : Prop :=
  (Ends.sheet I k = k ∧ Ends.sheet I l = l) ∨ (Ends.sheet I k = l ∧ Ends.sheet I l = k)

theorem interval_open (e : Ends) (I : Fin 9) : IsOpen (e.interval I) := by
  fin_cases I <;> simp only [Ends.interval, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    first | exact isOpen_Iio | exact isOpen_Ioo | exact isOpen_Ioi

theorem pairAverage_reflected_analytic {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (I : Fin 9)
    {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k l : Fin 4) (hp : PairPreserved I k l) :
    AnalyticAt ℂ (reflectedPair (pairAverage (y k) (y l)) (fun z => (1 : ℂ) * pairAverage (y k) (y l) z)) (x : ℂ) := by
  have hf : UpperGerm (y k) x := (hy.y_real I x hx hx0 k).1
  have hg : UpperGerm (y l) x := (hy.y_real I x hx hx0 l).1
  apply ((hf.add hg).div_const 2).reflected_analytic (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hnear : ∀ᶠ u : ℝ in 𝓝 x, u ∈ e.interval I ∧ u ≠ 0 := by
    filter_upwards [(interval_open e I).mem_nhds hx, isOpen_ne.mem_nhds hx0] with u hu hu0
    exact ⟨hu,hu0⟩
  filter_upwards [hnear] with u hu
  have hk : star (y k u) = y (Ends.sheet I k) u := by simpa only [starRingEnd_apply] using (hy.y_real I u hu.1 hu.2 k).2
  have hl : star (y l u) = y (Ends.sheet I l) u := by simpa only [starRingEnd_apply] using (hy.y_real I u hu.1 hu.2 l).2
  change star ((y k u + y l u) / 2) = 1 * ((y k u + y l u) / 2)
  rw [star_div₀, star_add, hk, hl]
  rcases hp with ⟨hpk,hpl⟩ | ⟨hpk,hpl⟩ <;> rw [hpk,hpl] <;> simp only [star_ofNat, one_mul] <;> ring

theorem pairAverage_reflected_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k l : Fin 4) {U : Set ℂ}
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → ∃ I : Fin 9, x ∈ e.interval I ∧ x ≠ 0 ∧ PairPreserved I k l) :
    DifferentiableOn ℂ (reflectedPair (pairAverage (y k) (y l)) (pairAverage (y k) (y l))) U := by
  have hf : DifferentiableOn ℂ (pairAverage (y k) (y l)) {z : ℂ | 0 < z.im} :=
    ((hy.y_holo k).add (hy.y_holo l)).div_const 2
  apply reflectedPair_holo hf hf
  intro x hx
  obtain ⟨I,hIx,hx0,hp⟩ := hreal x hx
  simpa only [one_mul] using pairAverage_reflected_analytic hy I hIx hx0 k l hp

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
