module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.HalfForm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem Ends.exists_interval_of_ne (e : Ends) {x : ℝ}
    (hu : x ≠ e.uL) (hn : x ≠ -1) (hcb : x ≠ e.cb) (hs1 : x ≠ e.s₁)
    (hs2 : x ≠ e.s₂) (ho : x ≠ 1) (hm1 : x ≠ e.m₁) (hm2 : x ≠ e.m₂) :
    ∃ I : Fin 9, x ∈ e.interval I := by
  by_cases h : x<e.uL
  · exact ⟨0,h⟩
  have hU : e.uL<x := lt_of_le_of_ne (le_of_not_gt h) hu.symm
  by_cases h : x < -1
  · exact ⟨1,hU,h⟩
  have hN : -1<x := lt_of_le_of_ne (le_of_not_gt h) hn.symm
  by_cases h : x<e.cb
  · exact ⟨2,hN,h⟩
  have hC : e.cb<x := lt_of_le_of_ne (le_of_not_gt h) hcb.symm
  by_cases h : x<e.s₁
  · exact ⟨3,hC,h⟩
  have hS1 : e.s₁<x := lt_of_le_of_ne (le_of_not_gt h) hs1.symm
  by_cases h : x<e.s₂
  · exact ⟨4,hS1,h⟩
  have hS2 : e.s₂<x := lt_of_le_of_ne (le_of_not_gt h) hs2.symm
  by_cases h : x<1
  · exact ⟨5,hS2,h⟩
  have hO : 1<x := lt_of_le_of_ne (le_of_not_gt h) ho.symm
  by_cases h : x<e.m₁
  · exact ⟨6,hO,h⟩
  have hM1 : e.m₁<x := lt_of_le_of_ne (le_of_not_gt h) hm1.symm
  by_cases h : x<e.m₂
  · exact ⟨7,hM1,h⟩
  exact ⟨8,lt_of_le_of_ne (le_of_not_gt h) hm2.symm⟩

 theorem four_square_charts {y : Fin 4 → ℂ → ℂ} {e : ℝ}
    (h0 : HasSquareChart (y 0) e) (h1 : HasSquareChart (y 1) e)
    (h2 : HasSquareChart (y 2) e) (h3 : HasSquareChart (y 3) e) :
    ∀ k, HasSquareChart (y k) e := by
  intro k; fin_cases k <;> assumption

 theorem EndFields.sheet_square_chart_off_poles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (he : EndFields P e y) (hy : SheetFields P d e y)
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (k : Fin 4) : HasSquareChart (y k) x := by
  have row {a : ℝ} {s : ℂ} (hm : MeetAt s a (y 0) (y 2))
      (hs : s=(1/2 : ℂ) ∨ s=(-1/2 : ℂ)) (hp1 : PoleAt 0 a (y 1)) (hp3 : PoleAt 0 a (y 3)) :
      ∀ k, HasSquareChart (y k) a := by
    obtain ⟨h0,h2⟩ := MeetAt.square_charts hm hs
    exact four_square_charts h0 (PoleAt.zero_square_chart hp1) h2 (PoleAt.zero_square_chart hp3)
  have col {a : ℝ} (hm : MeetAt (1/2) a (y 2) (y 3))
      (hp0 : PoleAt 0 a (y 0)) (hp1 : PoleAt 0 a (y 1)) : ∀ k, HasSquareChart (y k) a := by
    obtain ⟨h2,h3⟩ := MeetAt.square_charts hm (Or.inl rfl)
    exact four_square_charts (PoleAt.zero_square_chart hp0) (PoleAt.zero_square_chart hp1) h2 h3
  by_cases hu : x=e.uL
  · subst x; exact row he.end_uL.1 (Or.inl rfl) he.end_uL.2.1 he.end_uL.2.2 k
  by_cases hcb : x=e.cb
  · subst x
    obtain ⟨h0,h1⟩ := MeetAt.square_charts he.end_cb.1 (Or.inl rfl)
    exact four_square_charts h0 h1 (PoleAt.zero_square_chart he.end_cb.2.1)
      (PoleAt.zero_square_chart he.end_cb.2.2) k
  by_cases hs1 : x=e.s₁
  · subst x; exact col he.end_s₁.1 he.end_s₁.2.1 he.end_s₁.2.2 k
  by_cases hs2 : x=e.s₂
  · subst x; exact col he.end_s₂.1 he.end_s₂.2.1 he.end_s₂.2.2 k
  by_cases hm1 : x=e.m₁
  · subst x; exact row he.end_m₁.1 (Or.inl rfl) he.end_m₁.2.1 he.end_m₁.2.2 k
  by_cases hm2 : x=e.m₂
  · subst x; exact row he.end_m₂.1 (Or.inl rfl) he.end_m₂.2.1 he.end_m₂.2.2 k
  by_cases hn : x=-1
  · subst x; exact row he.end_neg_one.1 (Or.inr rfl) he.end_neg_one.2.1 he.end_neg_one.2.2 k
  obtain ⟨I,hI⟩ := Ends.exists_interval_of_ne e hu hn hcb hs1 hs2 hx1 hm1 hm2
  obtain ⟨F,hF,hFg⟩ := (hy.y_real I x hI hx0 k).1
  apply square_chart_of_germ hF
  filter_upwards [hFg] with z hz hn hi
  exact hz hi

#print axioms EndFields.sheet_square_chart_off_poles
end CatalanCore.Uniform.Root.G239.Curve
